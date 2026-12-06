/**
 * Universities behind the problems (data/universities.json). Pure functions, no imports: lib/universities.ts wires
 * them to the data and the catalogue, tests/universities.test.mjs checks them.
 *
 * A problem's university comes from its own row in "problems", else from its source in "sources" (a professor's own
 * list, such as Green's 100 Open Problems). The cards show the university only; the professors appear on the
 * university's page.
 */

export type Uni = { slug: string; name: string; short: string; mark: string; url: string };
export type UniLink = { uni: string; people?: string[]; profile?: string; paper?: string };
export type UniData = { universities: Uni[]; sources: Record<string, UniLink>; problems: Record<string, UniLink> };
/** What a problem shows: its university, who posed it, and the page to contact them (their own, else the university's). */
export type UniOf = { uni: Uni; people: string[]; profile: string; paper: string | null };

export function uniIndex(d: UniData) {
  const bySlug = new Map(d.universities.map((u) => [u.slug, u]));
  const of = (id: string, source: string | null | undefined): UniOf | null => {
    const link = d.problems[id] ?? (source ? d.sources[source] : undefined);
    const uni = link ? bySlug.get(link.uni) : undefined;
    if (!link || !uni) return null;
    return { uni, people: link.people ?? [], profile: link.profile ?? uni.url, paper: link.paper ?? null };
  };
  return { bySlug, of };
}

/** Rows of a university page, filtered by status ("open", "solved", anything else for all) and by who posed them. */
export function filterUniRows<T extends { solved: boolean; people: string[] }>(rows: T[], q: { status?: string; by?: string }): T[] {
  return rows.filter((r) => (q.status === "open" ? !r.solved : q.status === "solved" ? r.solved : true) && (!q.by || r.people.includes(q.by)));
}
