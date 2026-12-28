From L3 Require Import b2_to_d1_level2 b2_to_s3_walk c2_to_c9_glue c4_to_e30_gen c7_to_e531_head d0_to_e18_cycle d18_to_d26_hand d25_to_s5_absorb
 e0_to_e0_fastphi e15_to_e17_bval e19_to_e29_pass e21_to_e196_balance e22_to_e57_ev e25_to_e67_next e25_to_e79_x3 e35_to_e702_origin e50_to_e54_e3end
 e50_to_e87_run e52_to_e52_e2 e56_to_e71_step e56_to_e84_odd e63_to_e72_lev r2_to_r6_sym.
From BusyCoq Require BB62 TM.
From L3 Require lin3z09_reg lin3zh_small lin3e23_val2.
From L3 Require Import lin3s9_blk.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3r_round lin3k_phi lin3e35_kap.
Import lin3r_rules lin3r_round lin3k_phi lin3d24_leftend lin3e65_lock lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require lin3e19_can lin3s7_blk lin3b1_jump.
Import lin3e56_memo lin3e56_k3 lin3e72_ind lin3e23_end lin3b2_rle lin3e63_step lin3e25_far2 lin3e79_x3 lin3e87_run lin3e13_turn lin3e19_land
 lin3e21_pass lin3e35_hcr lin3e36_res lin3e19_can lin3e50_sweep lin3s7_blk lin3e79_eng lin3e74_rec lin3s3_ret lin3s14_ltape lin3b1_jump lin3e21_res.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope N_scope.
(* Read the position from the base-four digits and their correction.
   T_rel says their sum is three times the position. *)
Definition valH (w : list ps) := lin3z09_reg.dv3 (TvF w + sD w).
Lemma valH_eq w : valH w = valW w.
Proof. unfold valH, TvF. rewrite lin3z09_reg.dv3_eq, rv_eq, <- Tv_ofdig4, <- T_rel, N.mul_comm. apply N.div_mul. discriminate. Qed.
Definition stackD d := rv (map (fun n => (n + 2)%nat) d).
Lemma stackD_eq d : stackD d = lin3k_phi.stk d.
Proof. apply rv_eq. Qed.
(* Only the comparison matters in 1 minus the quotient on naturals. *)
Definition hiL P Y := if Y <? 4 ^ N.of_nat (S P) then 1 else 0.
Lemma hiL_eq P Y : hiL P Y = hOf P Y.
Proof.
  unfold hiL, hOf. destruct (N.ltb_spec Y (4 ^ N.of_nat (S P))) as [H|H].
  - rewrite N.div_small by exact H. reflexivity.
  - pose proof (N.div_str_pos Y (4 ^ N.of_nat (S P))). pose proof (p4_pos (S P)). lia.
Qed.
Definition chunkL (P : nat) (C s g : N) : list run :=
  let Y := C - g in
  let w := lin3c7_cross.lowWL Y P in
  let h := hiL P Y in
  stackN (map N.of_nat (stackD (chD (chW (N.to_nat h) w)))) ++ [(S0, 2); (S1, (3 + (3 * (s - (valH w + offO P h)) + 2))%N)].
Fixpoint chunksL (P : nat) (C s d g : N) (cnt : nat) (L : list run) : list run :=
  match cnt with O => L | S c => chunkL P C s g ++ chunksL P C s d (16 * g + d) c L end.
Lemma chunksL_eq ka cnt L : forall a,
  chunksL (P0K ka) (Cn (P0K ka)) (s0N (P0K ka)) (dK ka) (lin3e21_res.gk (dK ka) (GK ka 0) a) cnt L = chunksRuns ka a cnt L.
Proof.
  induction cnt as [|c IH]; intro a; [reflexivity|]. cbn [chunksL chunksRuns].
  change (16 * lin3e21_res.gk (dK ka) (GK ka 0) a + dK ka) with (lin3e21_res.gk (dK ka) (GK ka 0) (S a)). rewrite IH. f_equal.
  unfold chunkL, chunkRuns. cbv zeta. rewrite stackD_eq, hiL_eq, lin3c7_cross.lowWL_eq, valH_eq. reflexivity.
Qed.
(* LOseq with the digits of the first word taken in one pass *)
Definition firstL (p : nat) (K : lin3e22_chk.lev) (G g : N) : list run :=
  let w := lin3c7_cross.lowWL (Z.to_N (lin3e29_chain.YsZ p K G g)) (2 * p + 5) in
  match stackD (dg w) with
  | s :: K' => stackN (map N.of_nat (lin3c9_glue.c7toks (lin3d31_child.keyE 0) s ++ (K' ++ [3%nat]))) ++ [(S0, 2); (S1, Z.to_N
      (2 + Z.of_N (cellsW (lin3e22_fam.wFresh (S p))) + Z.of_N G + Z.of_N (lin3e17_abs.absQ (6 * LpN p - 4) (lin3e17_val.dtsN p)) + Z.of_N g + 10 - Z.of_N (cellsW w))%Z)]
  | [] => []
  end.
Lemma firstL_eq p K G g : firstL p K G g = firstRuns p K G g.
Proof. unfold firstL. rewrite stackD_eq, lin3c7_cross.lowWL_eq. reflexivity. Qed.
Definition LOL (l : Lv) (Fb : N) : list run :=
  firstL (lp l) (KfL (lp l)) (lin3e79_eng.GsL l) (FbsL 1 l Fb) ++ stackN (deb (lp l) (lc l) (lgA l) (lgB l) (kOf l)) ++ stackN (lTkA l) ++ KAR.
Lemma LOL_eq Fb : LOL (seqL 0) Fb = LOseq 0 Fb.
Proof. unfold LOL. rewrite firstL_eq. reflexivity. Qed.
Definition x3F : lscfg :=
  let P := P0K 3 in
  deathX (stackN (dstkNN (lin3m2_rcfg.MdeathN P 2)) ++ chunksL P (Cn P) (s0N P) (dK 3) (GK 3 0) (kOf lv3) (LOL (seqL 0) (Fb1L 0))) (gDeath 0 lin3e23_val2.Fb00_e2) lin3e25_far2.Xfar.
Lemma deathX_ext L1 L2 g X : L1 = L2 -> deathX L1 g X = deathX L2 g X.
Proof. intros ->. reflexivity. Qed.
Theorem x3F_eq : x3F = x3.
Proof.
  unfold x3, xDeath, x3F, deathL. cbv zeta. rewrite LOL_eq, seq0_eq. apply deathX_ext.
  apply (f_equal (app (stackN (dstkNN (lin3m2_rcfg.MdeathN (P0K 3) 2))))).
  exact (chunksL_eq 3 (kOf lv3) _ 0).
Time Qed.
Import lin3zh_small.Script.
Definition sc3 : list instruction := [
 Walk; Jump 2; Step 20; Walk; Jump 4; Frame 1; Sweep; Frame 2; Walk; Jump 2; Front; Jump 1; Chain; Join; Place;
 Walk; Jump 3; Front; Jump 2; Frame 2; Walk; Jump 1; Frame 2; Walk; Jump 3; Step 20; Walk; Jump 1; Child; Jump 3;
 Frame 3; Walk; Absorb; Join; Jump 3; Frame 1; Walk; Jump 8; Frame 2; Walk; Jump 2; Frame 3; Walk; Absorb; Join;
 Front; Jump 2; Frame 2; Walk; Jump 1; Frame 2; Pack; Peel; Long 3; Fall 20; Walk; Long 1; Call; Place; Walk;
 Long 3; Fall 20; Walk; Long 1; Call; Cross; Long 2; Frame 3; Walk; Long 1; Absorb; Pair; Long 4; Fall 20; Walk;
 Long 3; Fall 20; Walk; Long 1; Call; Cross; Place; Walk; Long 3; Fall 20; Walk; Long 1; Call; Cross; Long 2;
 Frame 3; Walk; Long 1; Absorb; Pair; Long 2; Child; Long 3; Frame 3; Walk; Absorb; Peel; Join; Jump 2; Frame 1;
 Sweep; Frame 2; Walk; Descend; Explore 25; Frame 3; Walk; Frame 2; Pack; Peel; Long 5; Peel; Chain; Peel; Join;
 Jump 2; Step 20; Walk; Jump 3; Step 20; Walk; Jump 1; Call; Cross; Place; Walk; Jump 3; Step 20; Walk; Jump 1;
 Call; Cross; Jump 2; Frame 3; Walk; Jump 1; Absorb; Pair; Jump 4; Step 20; Walk; Jump 3; Step 20; Walk; Jump 1;
 Call; Cross; Place; Walk; Jump 3; Step 20; Walk; Jump 1; Call; Cross; Jump 2; Frame 3; Walk; Jump 1; Absorb;
 Pair; Jump 2; Child; Place; Peel; Walk; Long 3; Fall 20; Walk; Long 1; Call; Cross; Place; Walk; Long 3;
 Fall 20; Walk; Long 1; Call; Cross; Long 2; Frame 3; Walk; Long 1; Absorb; Pair; Long 4; Fall 20; Walk; Long 3;
 Fall 20; Walk; Long 1; Call; Cross; Place; Walk; Long 3; Fall 20; Walk; Long 1; Child; Cross; Long 2; Frame 3;
 Walk; Long 1; Absorb; Pair; Long 2; Child; Cross; Long 3; Frame 3; Walk; Absorb; Peel; Join; Jump 2; Step 20;
 Walk; Jump 3; Step 20; Walk; Jump 1; Call; Cross; Place; Walk; Jump 3; Step 20; Walk; Jump 1; Call; Cross;
 Jump 2; Frame 3; Walk; Jump 1; Absorb; Pair; Jump 4; Step 20; Walk; Jump 3; Step 20; Walk; Jump 1; Call; Cross;
 Place; Walk; Jump 3; Step 20; Walk; Jump 1; Call; Cross; Jump 2; Frame 3; Walk; Jump 1; Absorb; Pair; Jump 2;
 Child; Cross; Place; Peel; Walk; Long 3; Fall 20; Walk; Long 1; Call; Cross; Place; Walk; Long 3; Fall 20; Walk;
 Long 1; Call; Cross; Long 2; Frame 3; Walk; Long 1; Absorb; Pair; Long 4; Fall 20; Walk; Long 3; Fall 20; Walk;
 Long 1; Call; Cross; Place; Walk; Long 3; Fall 20; Walk; Long 1; Call; Cross; Long 2; Frame 3; Walk; Long 1;
 Absorb; Pair; Long 2; Child; Cross; Long 3; Frame 3; Walk; Absorb; Peel; Join; Child; Jump 1; Long 1; Frame 1;
 Sweep; Frame 1; Walk; Scan; Resume; Resume; Back; Back; Back; Back; Back; Back; Back; Back; Back; Back; Back;
 Back; Back; Back; Back; Back; Back; Back; Back; Back; Back; Back; Back; Back; Back; Back; Back; Back; Back;
 Back; Back; Back; Back; Back; Back; Back; Back; Back; Back; Read; Resume; Back; Back; Back; Back; Back; Back;
 Back; Back; Back; Back; Back; Back; Back; Back; Back; Back; Back; Back; Back; Back; Back; Back; Back; Back;
 Back; Back; Back; Back; Back; Back; Back; Back; Back; Back; Back; Back; Back; Back; Read; Peel; Long 1; Frame 2;
 Walk; Long 6; Frame 2; Walk; Long 1; Extend 10; Absorb; Join; Descend; Resume; Resume; Find; Find; Read; Resume;
 Find; Read; Long 3; Fall 20; Walk; Long 1; Call; Cross; Place; Walk; Long 3; Fall 20; Walk; Long 1; Call; Cross;
 Long 2; Frame 3; Walk; Long 1; Absorb; Pair; Long 4; Fall 20; Walk; Long 3; Fall 20; Walk; Long 1; Call; Cross;
 Place; Walk; Long 3; Fall 20; Walk; Long 1; Call; Cross; Long 2; Frame 3; Walk; Long 1; Absorb; Pair; Long 2;
 Child; Cross; Place; Peel; Walk; Long 3; Fall 20; Walk; Long 1; Call; Cross; Place; Walk; Long 3; Fall 20; Walk;
 Long 1; Call; Cross; Long 2; Frame 3; Walk; Long 1; Absorb; Pair; Long 4; Fall 20; Walk; Long 3; Fall 20; Walk;
 Long 1; Call; Cross; Place; Walk; Long 3; Fall 20; Walk; Long 1; Call; Cross; Long 2; Frame 3; Walk; Long 1;
 Absorb; Pair; Long 2; Child; Cross; Long 3; Frame 3; Walk; Absorb; Peel; Pair; Peel; Long 4; Fall 20; Walk;
 Long 3; Fall 20; Walk; Long 1; Call; Cross; Place; Walk; Long 3; Fall 20; Walk; Long 1; Call; Cross; Long 2;
 Frame 3; Walk; Long 1; Absorb; Pair; Long 4; Fall 20; Walk; Long 3; Fall 20; Walk; Long 1; Call; Cross; Place;
 Walk; Long 3; Fall 20; Walk; Long 1; Call; Cross; Long 2; Frame 3; Walk; Long 1; Absorb; Pair; Long 2; Child;
 Cross; Place; Peel; Walk; Long 3; Fall 20; Walk; Long 1; Call; Cross; Place; Walk; Long 3; Fall 20; Walk;
 Long 1; Call; Cross; Long 2; Frame 3; Walk; Long 1; Absorb; Pair; Long 4; Fall 20; Walk; Long 3; Fall 20; Walk;
 Long 1; Call; Cross; Place; Walk; Long 3; Fall 20; Walk; Long 1; Call; Cross; Long 2; Frame 3; Walk; Long 1;
 Absorb; Pair; Long 2; Child; Cross; Long 3; Frame 3; Walk; Absorb; Peel; Pair; Long 2; Child; Place; Peel; Walk;
 Long 3; Fall 20; Walk; Long 1; Call; Cross; Place; Walk; Long 3; Fall 20; Walk; Long 1; Call; Cross; Long 2;
 Frame 3; Walk; Long 1; Absorb; Pair; Long 4; Fall 20; Walk; Long 3; Fall 20; Walk; Long 1; Call; Cross; Place;
 Walk; Long 3; Fall 20; Walk; Long 1; Call; Cross; Long 2; Frame 3; Walk; Long 1; Absorb; Pair; Long 2; Child;
 Cross; Place; Peel; Walk; Long 3; Fall 20; Walk; Long 1; Call; Cross; Place; Walk; Long 3; Fall 20; Walk;
 Long 1; Call; Cross; Long 2; Frame 3; Walk; Long 1; Absorb; Pair; Long 4; Fall 20; Walk; Long 3; Fall 20; Walk;
 Long 1; Call; Cross; Place; Walk; Long 3; Fall 20; Walk; Long 1; Call; Cross; Long 2; Frame 3; Walk; Long 1;
 Absorb; Pair; Long 2; Child; Cross; Long 3; Frame 3; Walk; Absorb; Peel; Pair; Peel; Long 4; Fall 20; Walk;
 Long 3; Fall 20; Walk; Long 1; Child; Cross; Place; Walk; Long 3; Fall 20; Walk; Long 1; Call; Cross; Long 2;
 Frame 3; Walk; Long 1; Absorb; Pair; Long 4; Fall 20; Walk; Long 3; Fall 20; Walk; Long 1; Call; Cross; Place;
 Walk; Long 3; Fall 20; Walk; Long 1; Call; Cross; Long 2; Frame 3; Walk; Long 1; Absorb; Pair; Long 2; Child;
 Cross; Place; Peel; Walk; Long 3; Fall 20; Walk; Long 1; Call; Cross; Place; Walk; Long 3; Fall 20; Walk;
 Long 1; Call; Cross; Long 2; Frame 3; Walk; Long 1; Absorb; Pair; Long 4; Fall 20; Walk; Long 3; Fall 20; Walk;
 Long 1; Call; Cross; Place; Walk; Long 3; Fall 20; Walk; Long 1; Call; Cross; Place; Walk; Long 3; Fall 20;
 Walk; Long 1; Call; Cross; Place; Walk; Long 3; Fall 20; Walk; Long 1; Call; Cross; Place; Walk; Long 3;
 Fall 20; Walk; Long 1; Call; Cross; Place; Walk; Long 3; Fall 20; Walk; Long 1; Call; Cross; Place; Walk;
 Long 3; Fall 20; Walk; Long 1; Call; Cross; Place; Walk; Long 3; Fall 20; Walk; Long 3; Frame 1; Sweep; Frame 2;
 Walk; Front; Long 2; Frame 2; Walk; Long 1; Frame 3; Search 1; Long 2; Chain; Long 6; Explore 8; Long 1;
 Explore 6; Long 2; Explore 9; Long 1; Explore 8; Long 2; Frame 3; Walk; Long 1; Absorb; Pair; Long 16; Chain;
 Long 8; Frame 1; Walk; Long 4; Explore 6; Long 7; Explore 5; Long 3; Explore 7; Long 4; Explore 6; Long 2;
 Frame 3; Walk; Long 1; Absorb; Pair; Long 19; Chain; Long 7; Frame 1; Walk; Long 4; Explore 6; Long 8;
 Explore 5; Long 3; Explore 5; Long 5; Explore 6; Long 2; Frame 3; Walk; Long 1; Absorb; Pair; Long 11; Chain;
 Long 7; Frame 1; Walk; Long 5; Explore 10; Long 3; Explore 5; Long 3; Frame 3; Walk; Long 4; Frame 3; Walk;
 Absorb; Pair; Long 4; Frame 1; Sweep; Frame 2; Walk; Front; Long 2; Frame 2; Walk; Long 1; Frame 2; Pack; Peel;
 Long 5; Frame 2; Walk; Long 1; Peel; Chain; Peel; Long 7; Explore 6; Long 8; Explore 6; Long 7; Explore 6;
 Long 7; Explore 6; Long 2; Explore 4; Long 1; Explore 11; Long 3; Extend 19; Long 1; Extend 11; Absorb; Peel;
 Pair; Long 5; Frame 980; Walk; Peel; Front; Long 2; Frame 2; Walk; Long 1; Frame 2; Pack; Peel; Long 6; Frame 3;
 Search 1; Long 1; Peel; Chain; Peel; Long 6; Extend 14; Peel; Search 4; Long 1; Search 2; Extend 3; Absorb;
 Peel; Pair; Peel; Long 6; Peel; Long 1; Chain; Join].
Definition z3F : lscfg := lin3zh_small.runS false sc3 x3F.
Lemma z3F_view : viewE z3F (FVO 63084) lin3e52_e2.e2_s lin3e52_e2.e2_n lin3e52_e2.e2_K = true.
Proof. vm_cast_no_check (eq_refl true). Time Qed.
Lemma x3_z3F : sdenL x3 -[tm]->* sdenL z3F.
Proof. rewrite <- x3F_eq. exact (lin3zh_small.runS_ok false sc3 x3F). Time Qed.
Lemma x3_E2 : sdenL x3 -[tm]->* rden lin3e52_e2.e2_st (ls 0inf (map N.to_nat lin3e52_e2.e2_K ++ lin3d24_leftend.KA)) 0inf.
Proof.
  exact (eq_ind (sdenL z3F) (fun c => sdenL x3 -[tm]->* c) x3_z3F _ (viewE_ok z3F (FVO 63084) lin3e52_e2.e2_s lin3e52_e2.e2_n lin3e52_e2.e2_K z3F_view)).
Time Qed.
Theorem l3_sweep_end0 :
  lin3e23_end.Start (lp (seqL 0)) (map N.to_nat (lTkA (seqL 0))) (Z.to_N (lin3e23_end.G0Z (lp (seqL 0)) (KfL (lp (seqL 0))) (0 + 1 + 2)))
     lin3e23_val2.Fb00_e2 (den lin3e25_far2.Xfar 0inf)
  -[tm]->+ rden lin3e52_e2.e2_st (ls 0inf (map N.to_nat lin3e52_e2.e2_K ++ lin3d24_leftend.KA)) 0inf.
Proof. exact (progress_evstep_trans _ _ _ _ start_x3 x3_E2). Time Qed.
