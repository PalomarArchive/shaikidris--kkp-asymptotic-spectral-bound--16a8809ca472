#!/usr/bin/env python3
"""Bind the exact 1.17 source to the pinned Palomar request and render contracts."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import uuid

import yaml


def git(root, *args):
    return subprocess.check_output(["git", "-C", str(root), *args], text=True).strip()


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def exact_checkout(root, expected):
    if not re.fullmatch(r"[0-9a-f]{40}", expected):
        raise ValueError("Expected a full lowercase source or pipeline commit")
    if git(root, "rev-parse", "HEAD") != expected:
        raise ValueError("Checkout commit does not match its expected binding")
    if git(root, "status", "--porcelain"):
        raise ValueError("Checkout is dirty")


def contracts(pipeline):
    sys.path.insert(0, str(pipeline.resolve()))
    from scripts import render_challenge, submission_contract
    return submission_contract, render_challenge


def validate_request(contract, repository, commit, request_id, options):
    if options.get("authorization_relationship") not in contract.AUTHORIZATION_RELATIONSHIPS:
        raise ValueError("An explicit supported authorization relationship is required")
    event = {"inputs": {"repository": repository, "commit": commit,
        "request_id": request_id, "mode": "full", "options": json.dumps(options)}}
    values, parsed_id = contract.submission_request(event)
    if values["commit_sha"] != commit or parsed_id != request_id:
        raise ValueError("Parsed source request has a stale binding")
    return event


def validate_metadata(contract, path):
    return contract.load_formalization_metadata(path)


def validate_execution_profile(pipeline, identifier, workflow):
    if not isinstance(identifier, str) or not identifier.strip():
        raise ValueError("An explicit approved execution profile is required")
    sys.path.insert(0, str(pipeline.resolve()))
    from scripts.verification_profile import load_profile, profile_digest
    profile = load_profile(identifier)
    jobs = yaml.safe_load(workflow)["jobs"]
    binding = "${{ needs.guard.outputs.execution_profile }}"
    for job in ["preflight", "full"]:
        if jobs[job]["with"].get("execution_profile") != binding:
            raise ValueError("Verifier jobs must consume the guard's execution profile")
    if jobs["render"]["runs-on"] != "${{ fromJSON(needs.guard.outputs.runner_labels) }}":
        raise ValueError("Renderer must consume the approved profile's runner labels")
    if jobs["render"]["env"].get("PALOMAR_EXECUTION_PROFILE") != binding:
        raise ValueError("Renderer execution profile has a stale binding")
    return profile, profile_digest(profile)


def run(source, pipeline, source_sha, pipeline_sha, repository):
    exact_checkout(source, source_sha)
    exact_checkout(pipeline, pipeline_sha)
    config = json.loads((source / ".github/palomar-rehearsal.json").read_text())
    if config["repository"] != repository or config["pipeline_commit"] != pipeline_sha:
        raise ValueError("Repository or pipeline configuration does not match the request")
    if config["pipeline_repository"] != "PalomarRegistry/PalomarSubmission":
        raise ValueError("The canonical verifier repository is required")
    workflow = (source / ".github/workflows/rehearsal.yml").read_text()
    references = re.findall(r"uses:\s+PalomarRegistry/PalomarSubmission/[^\s@]+@([0-9a-f]+)", workflow)
    if not references or any(value != pipeline_sha for value in references):
        raise ValueError("Workflow reference and pipeline_commit differ")
    profile, profile_sha256 = validate_execution_profile(
        pipeline, config.get("execution_profile"), workflow)
    contract, renderer = contracts(pipeline)
    options = {key: config[key] for key in ["authorization_relationship",
        "comparator_config_path", "formalization_metadata_path"]}
    request_id = uuid.uuid4().hex[:12]
    validate_request(contract, repository, source_sha, request_id, options)
    metadata = source / options["formalization_metadata_path"]
    validate_metadata(contract, metadata)
    source_manifest = source / "lake-manifest.json"
    toolchain = (source / "lean-toolchain").read_text().strip()
    verso_sha = renderer.toolchain_verso_commit(toolchain)
    url = f"https://raw.githubusercontent.com/leanprover/verso/{verso_sha}/lake-manifest.json"
    manifest_bytes = subprocess.check_output([
        "curl", "--fail", "--silent", "--show-error", "--location", "--max-time", "60", url])
    merged = renderer.merge_renderer_manifest(
        json.loads(source_manifest.read_text()), json.loads(manifest_bytes), verso_sha)
    return {
        "status": "pass", "repository": repository, "source_sha": source_sha,
        "pipeline_sha": pipeline_sha, "request_id": request_id,
        "execution_profile": profile["id"],
        "execution_profile_sha256": profile_sha256,
        "runner_labels": json.dumps(profile["runner"].get("labels", [profile["runner"]["label"]])),
        "execution_profile_limits": profile["limits"],
        "preflight_request_id": uuid.uuid4().hex[:12], "render_request_id": uuid.uuid4().hex,
        "options": json.dumps(options, separators=(",", ":")),
        "metadata_sha256": sha256(metadata),
        "challenge_sha256": sha256(source / "Challenge.lean"),
        "source_manifest_sha256": sha256(source_manifest),
        "verso_sha": verso_sha,
        "verso_manifest_sha256": hashlib.sha256(manifest_bytes).hexdigest(),
        "merged_package_count": len(merged["packages"]),
    }


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--source", type=Path, required=True)
    p.add_argument("--pipeline", type=Path, required=True)
    p.add_argument("--source-sha", required=True)
    p.add_argument("--pipeline-sha", required=True)
    p.add_argument("--repository", required=True)
    p.add_argument("--output", type=Path, required=True)
    p.add_argument("--github-output", type=Path)
    args = p.parse_args()
    try:
        result = run(args.source.resolve(), args.pipeline.resolve(), args.source_sha,
            args.pipeline_sha, args.repository)
    except Exception as error:
        result = {"status": "fail", "error": str(error),
            "source_sha": args.source_sha, "pipeline_sha": args.pipeline_sha}
        args.output.write_text(json.dumps(result, indent=2) + "\n")
        print(json.dumps(result, indent=2))
        return 1
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    if args.github_output:
        with args.github_output.open("a") as out:
            for key in ["repository", "source_sha", "pipeline_sha", "request_id",
                        "preflight_request_id", "render_request_id", "options",
                        "challenge_sha256", "execution_profile", "runner_labels"]:
                out.write(f"{key}={result[key]}\n")
    print(json.dumps(result, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
