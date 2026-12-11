-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.StatisticalMechanics.Potts.StripDefectsWide.HardinA229692Strip

private theorem hardin229692_tail_eq {q k : ℕ}
    (H V : Finset (Fin k × Fin k)) (r : Fin k → Fin q)
    (rs : List (Fin k → Fin q)) :
    HardinA229692.tailDefects H V r rs = D5.S3.StatisticalMechanics.Potts.StripDefects.DefectTransfer.tailDefects H V r rs := by
  induction rs generalizing r with
  | nil => rfl
  | cons t ts ih =>
    simp only [HardinA229692.tailDefects, D5.S3.StatisticalMechanics.Potts.StripDefects.DefectTransfer.tailDefects,
      ih] <;> rfl

private theorem hardin229692_defects_eq (rs : List (Fin 6 → Fin 3)) :
    HardinA229692.defects HardinA229692.horizontal HardinA229692.antidiagonal rs =
      D5.S3.StatisticalMechanics.Potts.StripDefects.DefectTransfer.defects D5.S3.StatisticalMechanics.Potts.StripDefects.HardinA229584StripData.horizontal
        D5.S3.StatisticalMechanics.Potts.StripDefects.HardinA229584StripData.antidiagonal rs := by
  change HardinA229692.defects HardinA229692.horizontal HardinA229692.antidiagonal rs =
    D5.S3.StatisticalMechanics.Potts.StripDefects.DefectTransfer.defects HardinA229692.horizontal HardinA229692.antidiagonal rs
  cases rs with
  | nil => rfl
  | cons r rs =>
    simp only [HardinA229692.defects, D5.S3.StatisticalMechanics.Potts.StripDefects.DefectTransfer.defects,
      hardin229692_tail_eq] <;> rfl

private theorem hardin229692_count_eq (n : ℕ) :
    HardinA229692.a n = D5.S3.StatisticalMechanics.Potts.StripDefectsWide.HardinA229692Strip.a n := by
  first
  | rfl
  | unfold HardinA229692.a D5.S3.StatisticalMechanics.Potts.StripDefectsWide.HardinA229692Strip.a
    apply congrArg Finset.card
    ext A
    simp only [Finset.mem_filter, hardin229692_defects_eq] <;> rfl

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro n
  simpa only [hardin229692_count_eq] using D5.S3.StatisticalMechanics.Potts.StripDefectsWide.HardinA229692Strip.result n
