From L3 Require lin3e20_zone lin3e212_short lin3e221_loop lin3e38_lvl lin3e584_plan lin3e681_scale lin3e684_depth lin3e687_plan lin3e742_level lin3e769_width lin3i08_pass lin3i18_meter.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e56_memo lin3e72_ind lin3e84_seq lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e72_ind.seqL lin3e56_memo.lp lin3e35_kap.P0K.
Lemma scale_rel m : (4 <= m)%nat -> (lp (seqL m) <= lin3e35_kap.P0K (m + 4))%nat.
Proof.
  intro H. induction H as [|m H IH].
  - pose proof lin3e742_level.eighth_top. pose proof lin3e742_level.eighth_scale. change (4 + 4)%nat with 8%nat. lia.
  - rewrite (lin3e84_seq.lp_S m). change (S m + 4)%nat with (S (m + 4)).
    rewrite (lin3e212_short.next_scale (m + 4) ltac:(lia)). lia.
Qed.
Lemma line_low k i : (lin3e35_kap.PK k <= lin3e38_lvl.PL k i)%nat.
Proof. induction i as [|i IH]; [apply le_n|]. cbn [lin3e38_lvl.PL]. unfold lin3e20_zone.Pnx. lia. Qed.
Lemma alt_low k z : (13 * lin3e35_kap.P0K k + 17 + z <= lin3e584_plan.altitude k z)%nat.
Proof.
  pose proof (lin3e684_depth.altitude_line k z) as A. change (4 + z)%nat with (S (3 + z)) in A.
  cbn [lin3e38_lvl.PL] in A. pose proof (line_low k (3 + z)) as B.
  unfold lin3e20_zone.Pnx in A. unfold lin3e35_kap.PK in B. lia.
Qed.
Lemma limit_low k z early : (lin3e584_plan.altitude k z <= lin3e769_width.upperLimit k z early)%nat.
Proof.
  destruct (lin3e687_plan.touch_prices k z) as [A B]. unfold lin3e769_width.upperLimit. destruct early; lia.
Qed.
Theorem start_cap_level m b i early : (4 <= m)%nat -> Nat.odd m = true ->
  lin3i08_pass.startMeter m b <=
  lin3e93_sweep.p4 (lin3e769_width.upperLimit (lin3e221_loop.level m) i early - 7).
Proof.
  intros H Ho. refine (Z.le_trans _ _ _ (lin3i18_meter.start_cap m b Ho) _).
  rewrite lin3e93_sweep.p4_eq. apply Z.pow_le_mono_r; [lia|].
  pose proof (scale_rel m H) as S1. pose proof (alt_low (lin3e221_loop.level m) i) as A.
  pose proof (limit_low (lin3e221_loop.level m) i early) as L.
  pose proof (lin3e681_scale.scale_large (lin3e221_loop.level m) ltac:(unfold lin3e221_loop.level; lia)) as G.
  replace (lin3e221_loop.level m) with (m + 4)%nat in * by (unfold lin3e221_loop.level; lia).
  revert S1 A L G. generalize (lin3e35_kap.P0K (m + 4)) (lp (seqL m)) (lin3e584_plan.altitude (m + 4) i)
    (lin3e769_width.upperLimit (m + 4) i early). intros. lia.
Qed.
