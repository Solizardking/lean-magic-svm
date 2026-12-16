import { readFileSync } from "node:fs";

/** Parsed JSON from `../vectors/<name>`; callers declare the vector shape they expect. */
export function vector<T>(name: string): T {
  return JSON.parse(readFileSync(new URL(`../../vectors/${name}`, import.meta.url), "utf8")) as T;
}
