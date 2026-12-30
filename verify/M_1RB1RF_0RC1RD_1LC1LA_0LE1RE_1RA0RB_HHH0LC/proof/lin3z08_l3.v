From L3 Require Import b2_to_d1_level2 b2_to_s3_walk e22_to_e57_ev e25_to_e67_next e25_to_e79_x3
 e50_to_e54_e3end e50_to_e87_run e52_to_e52_e2 e56_to_e84_odd e63_to_e72_lev r2_to_r6_sym.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3zh_small lin3e23_val2 lin3r_rules lin3r_round lin3b1_jump.
From Coq Require Import List Arith NArith ZArith.
Import ListNotations lin3r_rules lin3r_round lin3b1_jump lin3e65_lock lin3e56_memo
 lin3e72_ind lin3e23_end lin3e79_x3 lin3e87_run lin3e50_sweep lin3b2_rle lin3s14_ltape.
Local Open Scope N_scope.
Import lin3zh_small.Script.
(* The first descent goes from 488 to 487.  The others reach 1. *)
Definition sc3 : list instruction :=
  let frontFrame := [Front; Fast 2; Frame 2; Fast 2] in
  let toPair := [Fast 2; Frame 3; Fast 2; Absorb; Pair] in
  let placeCross := [Place; Fast 26; Child; Cross] in
  let placePair := placeCross ++ toPair in
  let twoPairs := placePair ++ [Fast 50; Child; Cross] ++ placePair ++ [Fast 2; Child] in
  let crossPairs := [Child; Cross] ++ twoPairs ++ [Cross] in
  let peelPairs := crossPairs ++ [Place; Peel; Fast 26] ++ crossPairs ++
                   [Fast 3; Frame 3; Fast 1; Absorb; Peel] in
  [Fast 28; Frame 1; Sweep; Frame 2; Fast 3; FrontOne; Fast 1; Chain; Join; Place; Fast 4] ++ frontFrame ++
  [Frame 2; Fast 26; Child; Fast 3; Frame 3; Fast 1; Absorb; Join; Fast 3; Frame 1; Fast 9; Frame 2; Fast 3;
  Frame 3; Fast 1; Absorb; Join] ++ frontFrame ++ [Frame 2; Pack; Peel; Fast 25; Child] ++ twoPairs ++
  [Fast 3; Frame 3; Fast 1; Absorb; Peel; Join; Fast 2; Frame 1; Sweep; Frame 2; Fast 1; Descend; Explore 25;
  Frame 3; Fast 1; Frame 2; Pack; Peel; Fast 5; Peel; Chain; Peel; Join; Fast 48; Child; Cross] ++
  twoPairs ++ [Place; Peel; Fast 26] ++ crossPairs ++ [Fast 3; Frame 3; Fast 1; Absorb; Peel; Join;
  Fast 48] ++ peelPairs ++ [Join; Child; Fast 2; Frame 1; Sweep; Frame 1; Fast 1; Scan; Resume; Resume;
  Fast 40; Resume; Fast 39; Peel; Fast 1; Frame 2; Fast 7; Frame 2; Fast 2; Extend 10; Absorb; Join; Descend;
  Resume; Resume; Frame 2; Fast 1; Resume; Frame 1; Fast 26] ++ peelPairs ++ [Pair; Peel; Fast 50] ++
  peelPairs ++ [Pair; Fast 2; Child; Place; Peel; Fast 26] ++ peelPairs ++ [Pair; Peel; Fast 50] ++
  crossPairs ++ [Place; Peel; Fast 26; Child; Cross] ++ placePair ++ [Fast 50; Child; Cross] ++
  placeCross^^6 ++ [Place; Fast 28; Frame 1; Sweep; Frame 2; Fast 1] ++ frontFrame ++ [Frame 3; Search 1;
  Fast 2; Chain; Fast 6; Explore 8; Fast 1; Explore 6; Fast 2; Explore 9; Fast 1; Explore 8] ++ toPair ++
  [Fast 16; Chain; Fast 8; Frame 1; Fast 5; Explore 6; Fast 7; Explore 5; Fast 3; Explore 7; Fast 4;
  Explore 6] ++ toPair ++ [Fast 19; Chain; Fast 7; Frame 1; Fast 5; Explore 6; Fast 8; Explore 5; Fast 3;
  Explore 5; Fast 5; Explore 6] ++ toPair ++ [Fast 11; Chain; Fast 7; Frame 1; Fast 6; Explore 10; Fast 3;
  Explore 5; Fast 3; Frame 3; Fast 5; Frame 3; Fast 1; Absorb; Pair; Fast 4; Frame 1; Sweep; Frame 2;
  Fast 1] ++ frontFrame ++ [Frame 2; Pack; Peel; Fast 5; Frame 2; Fast 2; Peel; Chain; Peel; Fast 7;
  Explore 6; Fast 8; Explore 6; Fast 7; Explore 6; Fast 7; Explore 6; Fast 2; Explore 4; Fast 1; Explore 11;
  Fast 3; Extend 19; Fast 1; Extend 11; Absorb; Peel; Pair; Fast 5; Frame 980; Fast 1; Peel] ++ frontFrame ++
  [Frame 2; Pack; Peel; Fast 6; Frame 3; Search 1; Fast 1; Peel; Chain; Peel; Fast 6; Extend 14; Peel;
  Search 4; Fast 1; Search 2; Extend 3; Absorb; Peel; Pair; Peel; Fast 6; Peel; Fast 1; Chain; Join].
Definition z3F : lscfg := lin3zh_small.runS false sc3 x3.
Lemma z3F_view : viewE z3F (FVO (N.to_nat 63084)) lin3e52_e2.e2_s lin3e52_e2.e2_n lin3e52_e2.e2_K = true.
Proof. vm_cast_no_check (eq_refl true). Time Qed.
Lemma x3_z3F : sdenL x3 -[tm]->* sdenL z3F.
Proof. exact (lin3zh_small.runS_ok false sc3 x3). Time Qed.
Lemma x3_E2 : sdenL x3 -[tm]->* rden lin3e52_e2.e2_st (ls 0inf (map N.to_nat lin3e52_e2.e2_K ++ lin3d24_leftend.KA)) 0inf.
Proof.
  exact (eq_ind (sdenL z3F) (fun c => sdenL x3 -[tm]->* c) x3_z3F _ (viewE_ok z3F (FVO (N.to_nat 63084)) lin3e52_e2.e2_s lin3e52_e2.e2_n lin3e52_e2.e2_K z3F_view)).
Time Qed.
Theorem l3_sweep_end0 :
  lin3e23_end.Start (lp (seqL 0)) (map N.to_nat (lTkA (seqL 0))) (Z.to_N (lin3e23_end.G0Z (lp (seqL 0)) (KfL (lp (seqL 0))) (0 + 1 + 2)))
     lin3e23_val2.Fb00_e2 (den lin3e25_far2.Xfar 0inf)
  -[tm]->+ rden lin3e52_e2.e2_st (ls 0inf (map N.to_nat lin3e52_e2.e2_K ++ lin3d24_leftend.KA)) 0inf.
Proof. exact (progress_evstep_trans _ _ _ _ start_x3 x3_E2). Time Qed.
