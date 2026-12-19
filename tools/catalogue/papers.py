"""The paper list of Formal Network Science, read from GitHub.

The hubs are the repositories with the role `hub` in the root's `collection/repos.toml`; the papers
are those of each hub's `catalog/papers.toml`. A question names the paper that poses it, and a
published answer names the papers it rests on, by their ID in this list.
"""
import tomllib
import urllib.request

RAW = "https://raw.githubusercontent.com/formal-network-science/{repo}/main/{path}"


def fetch(repo, path):
    with urllib.request.urlopen(RAW.format(repo=repo, path=path), timeout=60) as response:
        return tomllib.loads(response.read().decode("utf-8"))


def load_papers():
    """Each listed paper by ID: its hub, family, place in the family and citation."""
    registry = fetch("lean4-netsci", "collection/repos.toml")
    hubs = [repo["name"] for repo in registry["repo"] if repo.get("role") == "hub"]
    papers = {}
    for repo in hubs:
        catalog = fetch(repo, "catalog/papers.toml")
        families = {family["id"]: family["title"] for family in catalog.get("family", [])}
        for paper in catalog.get("paper", []):
            if paper["id"] in papers:
                raise ValueError(f"paper {paper['id']} is listed by {papers[paper['id']]['repo']} and {repo}")
            papers[paper["id"]] = {
                "repo": repo,
                "hub": repo.removeprefix("lean4-netsci-"),
                "family": families.get(paper["family"], ""),
                "family_id": paper["family"],
                "order": paper.get("order", 0),
                "title": paper.get("title", ""),
                "authors": paper.get("authors", ""),
                "year": paper.get("year", ""),
                "url": paper.get("url", ""),
            }
    return papers
