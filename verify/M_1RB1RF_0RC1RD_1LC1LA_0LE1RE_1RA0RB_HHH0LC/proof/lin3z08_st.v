From L3 Require Import b2_to_s3_walk d25_to_s5_absorb d27_to_s14_ffast e22_to_e57_ev e25_to_e67_next e25_to_e79_x3 e56_to_e71_step e56_to_e84_odd
 e63_to_e72_lev r2_to_r6_sym r_to_t_count s14_to_zh_engine.
From BusyCoq Require BB62 TM.
From L3 Require lin3zh_small lin3e23_val2.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3k_phi.
Import lin3r_rules.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require lin3b1_jump lin3b2_sim.
Import lin3e65_lock lin3e72_ind lin3e56_memo lin3e56_k3 lin3e23_end lin3b2_rle lin3b2_sim lin3s11_tape lin3s14_ltape lin3e25_sim.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope N_scope.
Local Notation Start3 R := (lin3e23_end.Start (lp (seqL 0)) (map N.to_nat (lTkA (seqL 0))) (Z.to_N (lin3e23_end.G0Z (lp (seqL 0)) (KfL (lp (seqL 0))) (0 + 1 + 2)))
     lin3e23_val2.Fb00_e2 R).
Local Notation Far3 := (den lin3e25_far2.Xfar 0inf).
Definition G3 : N := Z.to_N (lin3e23_end.G0Z 242 (KfL 242) 3).
Definition fullS (z : lscfg) : bool :=
  match z with
  | (((C, LL, S1, RR), Z), []) =>
     runs_eqb LL (lmL (lTkA lv3)) &&
     runs_eqb (RR ++ matI Z) (memW 243 ++ (S0, G3) :: trN (hcN (242 - 1)) (DdR ++ (S0, lin3e23_val2.Fb00_e2) :: lin3e25_far2.Xfar))
  | _ => false
  end.
Lemma fullS_ok z : fullS z = true ->
  sdenL z = lin3e23_end.Start 242 (map N.to_nat (lTkA lv3)) G3 lin3e23_val2.Fb00_e2 (den lin3e25_far2.Xfar 0inf).
Proof.
  destruct z as [[[[[q LL] hs] RR] Z] ZL]. unfold fullS.
  destruct q; try discriminate. destruct hs; try discriminate. destruct ZL; try discriminate.
  intro H. apply andb_prop in H as [H1 H2].
  apply runs_eqb_eq in H1. apply runs_eqb_eq in H2.
  subst LL. rewrite sdenL_eq. cbn [matL den]. rewrite <- lin3b2_sim.den_app, H2.
  assert (HM : lin3s2_train.memOK 243 (DgF 243) = true) by (vm_compute; reflexivity).
  pose proof (member_end 243 (lTkA lv3) ((S0, G3) :: trN (hcN (242 - 1)) (DdR ++ (S0, lin3e23_val2.Fb00_e2) :: lin3e25_far2.Xfar)) HM) as E.
  rewrite denote_eq in E. rewrite E.
  cbn [den]. rewrite trN_den, hcN_eq, DdR_den. cbn [den]. reflexivity.
Qed.
(* from the blank tape, by lin3zh_small.runS *)
Definition s0 : lscfg := ((rc0, []), []).
Import lin3zh_small.Script.
Definition scS : list instruction :=
  [Fast 61; Descend; Fast 154; Absorb; Join; Fast 351; Sweep; Fast 2; Descend; Fast 37; Chain; Fast 9; Sweep;
  Fast 2; Descend; Fast 18; Chain; Join; Fast 232; Descend; Fast 599; Descend; Fast 632; Descend; Fast 657;
  Place; Fast 651; Descend; Fast 685; Descend; Fast 1116; Absorb; Fast 19; Sweep; Fast 5; Sweep; Fast 5;
  Sweep; Fast 5; Sweep; Fast 6; Sweep; Fast 5; Sweep; Fast 2; Descend; Fast 37; Sweep; Fast 13; Chain;
  Fast 13; Sweep; Fast 3; Descend; Fast 10; Chain; Join; Fast 942; Descend; Fast 34; Child; Fast 6; Absorb;
  Join; Fast 1544; Sweep; Fast 2; Descend; Fast 11; Chain; Fast 595; Frame 1; Fast 951; Child; Fast 3; Sweep;
  Fast 4; Descend; Fast 53; Absorb; Pair; Fast 6; Chain; Fast 13; Chain; Join; Descend; Fast 1779; Place;
  Fast 1798; Absorb; Fast 1079; Place; Fast 653; Sweep; Fast 3; Descend; Fast 1875; Absorb; Fast 1830; Sweep;
  Fast 21; Place; Fast 1757; Chain; Fast 122; Absorb; Fast 1777; Chain; Fast 28; Sweep; Fast 52; Place;
  Fast 272; Place; Fast 1150; Child; Fast 113; Absorb; Fast 1830; Sweep; Fast 70; Place; Fast 1873; Absorb;
  Fast 331; Place; Fast 1424; Sweep; Fast 88; Place; Fast 273; Place; Fast 1597; Absorb; Fast 1566; Front;
  Fast 90; Sweep; Fast 93; Place; Fast 273; Place; Fast 1150; Child; Fast 178; Absorb; Fast 1779; Chain;
  Fast 28; Sweep; Fast 124; Place; Fast 1931; Absorb; Fast 1581; Front; Fast 90; Sweep; Fast 142; Place;
  Fast 1941; Absorb; Fast 1830; Sweep; Fast 160; Place; Fast 1520; Child; Fast 180; Absorb; Fast 1556; Child;
  Fast 23; Sweep; Fast 166; Place; Fast 1520; Child; Fast 204; Absorb; Fast 1080; Place; Fast 379; Child;
  Fast 23; Sweep; Fast 196; Place; Fast 2034; Absorb; Fast 274; Frame 1; Fast 1555; Sweep; Fast 214; Descend;
  Fast 1081; Place; Fast 600; Chain; Fast 243; Absorb; Fast 1830; Sweep; Fast 219; Place; Fast 1506; Pair;
  Fast 501; Absorb; Fast 1777; Chain; Fast 28; Sweep; Fast 250; Place; Fast 1561; Front; Fast 264; Frame 1;
  Fast 88; Absorb; Fast 1556; Child; Fast 23; Sweep; Fast 268; Place; Fast 735; Pair; Fast 996; Chain;
  Fast 301; Absorb; Fast 1779; Chain; Fast 28; Sweep; Fast 273; Place; Fast 272; Place; Fast 1150; Child;
  Fast 327; Absorb; Fast 1830; Sweep; Fast 22; Frame 1; Fast 281; Place; Fast 278; Place; Fast 1150; Child;
  Fast 372; Absorb; Fast 600; Frame 1; Fast 957; Child; Fast 23; Sweep; Fast 310; Place; Fast 1742; Chain;
  Fast 380; Absorb; Fast 314; Place; Fast 1110; Frame 1; Fast 121; Descend; Fast 39; Chain; Fast 28; Sweep;
  Fast 340; Descend; Fast 1081; Place; Fast 600; Chain; Fast 369; Absorb; Fast 662; Frame 1; Fast 427; Place;
  Fast 601; Chain; Fast 28; Sweep; Fast 345; Descend; Fast 2191; Absorb; Fast 1830; Sweep; Fast 376; Place;
  Fast 277; Place; Fast 1150; Child; Fast 426; Absorb; Fast 1556; Child; Fast 23; Sweep; Fast 394; Descend;
  Fast 1552; Child; Fast 429; Absorb; Fast 1779; Chain; Fast 28; Sweep; Fast 412; Place; Fast 1049; Place;
  Fast 228; Frame 1; Fast 158; Descend; Fast 37; Chain; Fast 423; Absorb; Fast 1556; Child; Fast 23; Sweep;
  Fast 430; Place; Fast 1520; Child; Fast 481; Absorb; Fast 1556; Child; Fast 23; Sweep; Fast 448; Place;
  Fast 1060; Place; Fast 601; Chain; Fast 464; Absorb; Fast 1779; Chain; Fast 28; Sweep; Fast 454; Place;
  Fast 1570; Descend; Fast 37; Chain; Fast 506; Absorb; Fast 1085; Place; Fast 601; Chain; Fast 28; Sweep;
  Fast 471; Place; Fast 1741; Chain; Fast 391; Sweep; Fast 60; Frame 1; Fast 88; Absorb; Fast 1556; Child;
  Fast 23; Sweep; Fast 502; Place; Fast 1530; Descend; Fast 38; Chain; Fast 496; Absorb; Fast 25; Sweep] ++
  [Fast 6; Sweep]^^13 ++ [Fast 26; Sweep; Fast 6; Sweep; Fast 6; Sweep; Fast 7; Sweep; Fast 6; Sweep; Fast 7;
  Sweep] ++ [Fast 6; Sweep]^^5 ++ [Fast 7; Sweep; Fast 6; Sweep; Fast 3; Descend; Fast 31; Frame 1; Fast 5;
  Sweep; Fast 26; Chain; Fast 5; Place; Fast 2; Descend; Fast 34; Child; Fast 8; Absorb; Fast 32; Absorb;
  Pair; Fast 10; Chain; Join; Descend; Fast 74; Front; Fast 14; Chain; Fast 5; Place; Fast 48; Front;
  Fast 14; Chain; Fast 5; Cross; Fast 7; Absorb; Pair; Fast 129; Front; Fast 16; Chain; Fast 5; Cross; Place;
  Fast 67; Front; Fast 11; Chain; Fast 5; Cross; Fast 7; Absorb; Pair; Fast 2; Child; Fast 14; Absorb; Join;
  Fast 69; Descend; Fast 15; Chain; Fast 5; Cross; Place; Fast 48; Descend; Fast 11; Chain; Fast 5; Cross;
  Fast 7; Absorb; Pair; Fast 91; Descend; Fast 15; Chain; Fast 5; Cross; Place; Fast 26; Child; Cross;
  Fast 7; Absorb; Pair; Fast 2; Child; Place; Fast 48; Front; Fast 11; Chain; Fast 5; Cross; Place; Fast 26;
  Child; Cross; Fast 7; Absorb; Pair; Fast 91; Front; Fast 11; Chain; Fast 5; Cross; Place; Fast 30; Sweep;
  Fast 3; Front; Fast 11; Chain; Fast 57; Absorb; Pair; Fast 7; Sweep; Fast 3; Front; Fast 17; Chain;
  Fast 24; Absorb; Join; Fast 3; Sweep; Fast 3; Descend; Fast 18; Chain; Join; Fast 240; Frame 1; Fast 837;
  Place; Fast 388; Descend; Fast 37; Chain; Fast 523; Descend; Fast 720; Absorb; Fast 795; Descend; Fast 582;
  Absorb; Fast 308; Descend; Fast 326; Absorb; Fast 253; Frame 1; Fast 55; Descend; Fast 411; Child;
  Fast 532; Descend; Fast 309; Descend; Fast 332; Absorb; Fast 809; Descend; Fast 37; Chain; Fast 520;
  Absorb; Fast 14; Child; Place; Fast 278; Place; Fast 1150; Child; Fast 375; Frame 1; Fast 199; Descend;
  Fast 328; Place; Fast 1160; Descend; Fast 588; Absorb; Fast 332; Place; Fast 1150; Child; Fast 470; Sweep;
  Fast 81; Place; Fast 664; Absorb; Fast 785; Child; Fast 509; Absorb; Fast 14; Child; Fast 44].
Definition zs : lscfg := lin3zh_small.runS true scS s0.
Lemma zs_view : fullS zs = true.
Proof. vm_cast_no_check (eq_refl true). Time Qed.
Lemma s0_den : sdenL s0 = c0.
Proof. exact (eq_trans (eq_sym (lin3zh_engine.norm_den s0)) denote_rc0). Qed.
Lemma s0_zs : sdenL s0 -[tm]->* sdenL zs.
Proof. exact (lin3zh_small.runS_ok true scS s0). Time Qed.
Lemma zs_start3 : sdenL zs = Start3 Far3.
Proof. exact (fullS_ok zs zs_view). Qed.
Theorem blank_start3 : c0 -[tm]->* Start3 Far3.
Proof. rewrite <- s0_den. exact (eq_ind (sdenL zs) (fun c => sdenL s0 -[tm]->* c) s0_zs _ zs_start3). Time Qed.
