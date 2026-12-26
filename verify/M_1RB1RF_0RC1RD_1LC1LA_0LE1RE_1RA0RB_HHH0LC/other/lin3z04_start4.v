From BusyCoq Require BB62.
From L3 Require lin3c7_cross lin3c9_glue.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3d31_child lin3s7_blk lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e56_memo lin3e55_chk lin3e23_val3 lin3b2_rle lin3s3_ret lin3s11_tape lin3s14_ltape lin3b1_jump lin3e0_fastphi lin3e21_res lin3e79_eng lin3e55_off lin3e76_stop lin3e81_le lin3e81_gen lin3e81_rec lin3e81_inst lin3e63_step lin3e19_land lin3e19_can lin3e21_pass lin3e35_hcr lin3e36_res lin3e13_turn.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope N_scope.
Fixpoint valH (w : list ps) : N * N := match w with [] => (0, 1) | x :: v => let '(a, m) := valH v in (offp x m + a, 4 * m + 1) end.
Lemma LpN_S p : LpN (S p) = 4 * LpN p + 1.
Proof. rewrite <- !lin3e0_fastphi.LpF_eq. unfold lin3e0_fastphi.LpF. reflexivity. Qed.
Lemma valH_eq w : valH w = (valW w, LpN (length w)).
Proof. induction w as [|x v IH]; [reflexivity|]. cbn [valH valW length]. rewrite IH, LpN_S. reflexivity. Qed.
Definition chunkL (P : nat) (C s g : N) : list run :=
  let Y := C - g in
  let w := lin3c7_cross.lowWL Y P in
  let h := hOf P Y in
  stackN (map N.of_nat (chK (chW (N.to_nat h) w))) ++ [(S0, 2); (S1, (3 + (3 * (s - (fst (valH w) + offO P h)) + 2))%N)].
Fixpoint chunksL (P : nat) (C s d g : N) (cnt : nat) (L : list run) : list run :=
  match cnt with O => L | S c => chunkL P C s g ++ chunksL P C s d (16 * g + d) c L end.
Lemma chunksL_eq ka cnt L : forall a,
  chunksL (P0K ka) (Cn (P0K ka)) (s0N (P0K ka)) (dK ka) (lin3e21_res.gk (dK ka) (GK ka 0) a) cnt L = chunksRuns ka a cnt L.
Proof.
  induction cnt as [|c IH]; intro a; [reflexivity|]. cbn [chunksL chunksRuns].
  change (16 * lin3e21_res.gk (dK ka) (GK ka 0) a + dK ka) with (lin3e21_res.gk (dK ka) (GK ka 0) (S a)). rewrite IH. f_equal.
  unfold chunkL, chunkRuns. cbv zeta. rewrite lin3c7_cross.lowWL_eq, valH_eq. reflexivity.
Qed.
Definition firstRunsL (M q : nat) (G g : N) : list run :=
  let w := lin3c7_cross.lowWL (Z.to_N (lin3e55_off.YF M q G g)) (M + q + 3) in
  match lin3k_phi.stk (dg w) with
  | s :: K' =>
    let t := lin3e55_off.tailF M q G in
    stackN (map N.of_nat (lin3c9_glue.c7toks (lin3d31_child.keyE 0) s ++ (K' ++ [3%nat]))) ++
    [(S0, 2); (S1, Z.to_N (lin3e55_off.tS t + (Z.of_N (lin3e55_off.tG t) + 4 + lin3e55_off.qKz (lin3e55_off.tq t - 1)) + Z.of_N g + 6 - Z.of_N (lin3s7_blk.cellsW w))%Z)]
  | [] => []
  end.
Lemma firstRunsL_eq M q G g : firstRunsL M q G g = firstRunsF M q G g.
Proof. unfold firstRunsL, firstRunsF, lin3e55_off.cntF, lin3e55_off.wJF. cbv zeta. rewrite lin3c7_cross.lowWL_eq. exact eq_refl. Qed.
Definition LErunsL (l : Lv) (Fb : N) (Dk : list N) : list run :=
  let o := oE l Fb in
  firstRunsL (S (S (lp l))) (lp l) (G1F (lp l) (ost2 o)) (Fb2F (lp l) (ost3 o))
  ++ stackN [2; 3 + Z.to_N (mRzF (lp l) (oe o))] ++ stackN Dk ++ stackN (lTkA l) ++ KAR.
Lemma LErunsL_eq l Fb Dk : LErunsL l Fb Dk = LEruns l Fb Dk.
Proof. unfold LErunsL, LEruns. cbv zeta. rewrite firstRunsL_eq. exact eq_refl. Qed.
Lemma deathXZ_ext L1 L2 g1 g2 X Z : L1 = L2 -> g1 = g2 -> deathXZ L1 g1 X Z = deathXZ L2 g2 X Z.
Proof. intros -> ->. reflexivity. Qed.
Definition x4F (X : list run) (Z : list titem) : lscfg :=
  let P := P0K 4 in
  deathXZ (stackN (dstkNN (MdeathN P 2)) ++ chunksL P (Cn P) (s0N P) (dK 4) (GK 4 0) (S (kOf lv4c)) (LErunsL lv4c (FbsG 2 lv4c) (debG lv4c)))
          (gDeathG 2 lv4c lin3e23_val3.Fb00_e3) X Z.
Theorem x4F_eq X Z : x4F X Z = x4 X Z.
Proof.
  unfold x4. rewrite <- xDeathEG_eq.
  transitivity (xDeathEG 2 lv4c lin3e23_val3.Fb00_e3 X Z); [|rewrite lv4c_eq; exact (eq_refl _)].
  unfold x4F, xDeathEG, deathL. cbv zeta. apply deathXZ_ext; [|exact (eq_refl _)].
  apply (f_equal (app (stackN (dstkNN (MdeathN (P0K 4) 2))))).
  refine (eq_trans (chunksL_eq 4 (S (kOf lv4c)) _ 0) _).
  apply (f_equal (chunksRuns 4 0 (S (kOf lv4c)))).
  exact (LErunsL_eq lv4c (FbsG 2 lv4c) (debG lv4c)).
Qed.
