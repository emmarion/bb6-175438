(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import b2_to_d1_level2 c0_to_c0_closure c1_to_z09_cross c3_to_d28_climb d0_to_e12_ret d26_to_e65_const e12_to_e17_bval e17_to_e19_step
 e19_to_e21_chk e22_to_e55_even e23_to_e56_k5 e25_to_e74_c0 e26_to_e485_digits e29_to_e55_aoff e29_to_e67_alg e36_to_e78_old e49_to_e95_spec
 e50_to_e87_run e54_to_e121_law e55_to_e63_step e56_to_e57_ev e67_to_e72_word e72_climb_to_climb e72_to_e74_stk e72_to_e76_stop e74_to_e196_spill
 e77_to_perf_ta e79_to_e455_front.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3perf_so.
(* valW and LpN (length w) in one pass *)
Import lin3e22_chk lin3e22_fam lin3e69_easy lin3e69_lci lin3e95_end lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d24_leftend
 lin3d26_debris lin3e21_chk lin3s7_blk lin3e23_body lin3e23_seq lin3e19_land lin3e65_lock lin3e35_kap lin3e55_off lin3e56_memo lin3e63_step
 lin3e55_chk lin3e76_stop lin3e76_gap lin3e76_res lin3e35_hcr lin3e36_res lin3e36_resK lin3e29_chain lin3e16_res lin3e21_res lin3e71_step
 lin3e50_sweep lin3e51_wakef lin3e58_eb lin3e77_end lin3e15_psi lin3e17_ddj lin3e65_const lin3e65_tp lin3e69_seq lin3e74_ctr lin3e72_word
 lin3e72_climb lin3e69_stop lin3e76_odd lin3e15_cross lin3e9_unit lin3e95_spec lin3e95_odd lin3e77_real lin3e29_first lin3e29_m3 lin3perf_ta.
Local Open Scope Z_scope.
Fixpoint valWP (w : list ps) : N * N :=
  match w with [] => (0, 1)%N | x :: v => let (a, l) := valWP v in (offp x l + a, 4 * l + 1)%N end.
Lemma valWP_ok w : valWP w = (valW w, LpN (length w)).
Proof. induction w as [|x v IH]; [reflexivity|]. cbn [valWP valW length]. rewrite IH. reflexivity. Qed.
(* Closed form of specO at an odd level, from the closed value of Y (Yodd_val). *)
Definition specC (p m0 : nat) : option (rst * N) :=
  let a := aL m0 in let pz := Z.of_nat p in let L := LN_ p in let E := 16 ^ Z.of_nat (kc p m0) in let P := 4 ^ Z.of_nat p in
  let G := 24 * L + (- (3312 + 5760 * a) * E - 678 - 2310 * a) / 15 in
  let T := 4 * (3 * L + 1) - 46 * (3 * a + 1) - 4 + 4 ^ Z.of_nat (S (S p)) - G in
  let Y := (47040 * (P * P) - 167040 * (P * E) + 390 * P - 1044 * E + 1920 * a + 624) / 15 in
  let w := lin3c7_cross.lowWL (Z.to_N Y) (2 * p + 5) in
  let g := EvES p (T + 2) + 4 - Y in
  let cnt := 2 + (pz + 2) + G + (6 * L + (6 * L - 24 - 6 * pz) / 3) + g + 10 - Z.of_N (cellsW w) in
  let Zf := shp 0 (List.tl w) ++ [pB] in
  Some ((FO (2 * p + 5) tE, stOf (2 * p + 5) false (fst (valWP Zf) - fex Zf), Z.to_N cnt + 3), 4)%N.
Theorem specO_short m0 l Fb0 : (1 <= m0)%nat -> Nat.odd m0 = true -> RealL m0 l -> specO m0 l Fb0 = specC (lp l) m0.
Proof.
  intros Hm Ho HR. pose proof HR as (_ & HN & HL & _).
  destruct (spec_odd m0 l Hm Ho HR Fb0) as (ES & _). pose proof (Yodd_val m0 l Hm Ho HR Fb0) as EY.
  destruct (G_val m0 l Hm HN HL) as [_ EG]. destruct (EvF_lv m0 l Hm HN HL) as [Ev Ecw].
  destruct (z_closed m0 l Hm HN HL (kOf l)) as [Ez _]. pose proof (kOf_val m0 l Hm HN HL) as Ek. fold (kc (lp l) m0) in Ek.
  pose proof (kOf_ge2 m0 l Hm HN HL) as K2.
  assert (Hp : (1 <= lp l)%nat) by (destruct HN; assumption).
  destruct (kOK_more (lp l) _ Hp (lin3e69_easy.kOK_KfL (lp l) Hp)) as [EFr _].
  pose proof (absQ_k (lp l) Hp) as Ea. pose proof (qKv_k (lp l) Hp) as Eq. apply div_of in Eq; [|lia].
  unfold GsL in EG. replace (S (Nat.pred (kOf l))) with (kOf l) in EG by lia.
  apply div_of in Ez; [|lia]. apply div_of in EY; [|lia]. 
  rewrite ES. unfold ZfO, specC, cntZ. cbv zeta. rewrite <- Ek.
  set (Gs := Z.to_N (cUA (lc l) + zA (lp l) (lc l) (lgA l) (lgB l) (kOf l))) in *. rewrite Ez in EG.
  set (g := FbQ _ _ _ _ _ _ _ _ _) in *.
  assert (Eg : Z.of_N g = EvES (lp l) (TsZ (lp l) (KfL (lp l)) Gs + 2) + 4 - YsZ (lp l) (KfL (lp l)) Gs g) by (unfold YsZ; ring).
  unfold wJs. rewrite EY in Eg |- *. rewrite <- lin3c7_cross.lowWL_eq, valWP_ok. cbn [fst]. fold (idx (shp 0 (List.tl (lin3c7_cross.lowWL (Z.to_N ((47040 * (4 ^ Z.of_nat (lp l) * 4 ^ Z.of_nat (lp l)) - 167040 * (4 ^ Z.of_nat (lp l) * 16 ^ Z.of_nat (kOf l)) + 390 * 4 ^ Z.of_nat (lp l) - 1044 * 16 ^ Z.of_nat (kOf l) + 1920 * aL m0 + 624) / 15)) (2 * lp l + 5))) ++ [pB])).
  rewrite EFr, Ecw, Ea, Eq, Eg. unfold TsZ. rewrite Ev, EG. reflexivity.
Qed.
End lin3perf_so.

Module lin3e77_i5.
Import lin3e29_chain lin3e21_res lin3e56_k5 lin3e64_end lin3e77_real lin3e63_step lin3e72_ind lin3e72_join lin3e74_rec lin3e71_step lin3e95_end
 lin3e35_kap lin3e36_res lin3perf_so.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma specO_setM m l a b fb : specO m (setM l a b) fb = specO m l fb.
Proof. unfold specO. rewrite lin3e81_inst.setM_kOf. reflexivity. Qed.
Lemma real5 : RealL 3 (setM lv5 0 0).
Proof. rewrite <- seq2_eq. exact (memo_seq_closed 2). Qed.
Lemma spec5 : specO 3 lv5 0%N = Some (e4b_st, 4%N).
Proof.
  rewrite <- (specO_setM 3 lv5 0 0 0%N). rewrite (specO_short 3 _ 0%N (le_S _ _ (le_S _ _ (le_n 1))) eq_refl real5).
  vm_cast_no_check (eq_refl (Some (e4b_st, 4%N))).
Qed.
Lemma G5 : gapEnd (3 + 2) 1953 4 = e4b_G.
Proof.
  pose proof (gap_odd 3 _ (le_S _ _ (le_S _ _ (le_n 1))) eq_refl real5) as E.
  rewrite lin3e81_inst.setM_kOf, lin3z06_k5.k5v in E.
  change (1958 - i0K (3 + 2) - 1)%nat with 1953%nat in E. rewrite E. vm_cast_no_check (eq_refl e4b_G).
Qed.
End lin3e77_i5.
