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
Definition scS : list instruction := [
 Start 34; Step 1; Locate 2; Walk; Step 1; Fast 22; Descend; Start 8; Step 5; Fast 3; Start 101; Step 1;
 Locate 2; Walk; Step 2; Locate 2; Walk; Step 3; Long 1; Fast 5; Start 1; Step 2; Locate 2; Walk; Step 2;
 Locate 3; Walk; Step 3; Locate 3; Walk; Absorb; Join; Step 22; Start 1; Step 3; Start 22; Step 1; Locate 1;
 Start 1; Step 3; Start 25; Step 5; Locate 1; Walk; Step 14; Start 1; Fast 10; Start 113; Step 2; Locate 1; Walk;
 Start 15; Step 3; Start 22; Step 1; Locate 1; Start 1; Step 3; Start 29; Step 1; Locate 1; Walk; Step 14;
 Fast 23; Start 8; Sweep; Start 2; Descend; Fast 33; Step 4; Chain; Step 5; Start 4; Sweep; Start 2; Descend;
 Start 9; Step 9; Chain; Join; Start 113; Step 2; Locate 1; Walk; Start 15; Step 3; Start 22; Step 1; Locate 1;
 Start 1; Step 3; Start 29; Step 1; Locate 1; Walk; Step 14; Fast 23; Descend; Fast 124; Step 2; Locate 1; Walk;
 Start 15; Step 3; Start 22; Step 1; Locate 1; Start 1; Step 3; Start 29; Step 1; Locate 1; Walk; Step 14;
 Fast 23; Start 1; Fast 9; Step 1; Fast 101; Step 22; Start 92; Step 2; Locate 1; Walk; Start 15; Step 3;
 Start 22; Step 1; Locate 1; Start 1; Step 3; Start 29; Step 1; Locate 1; Walk; Step 14; Fast 23; Step 1;
 Fast 10; Descend; Fast 124; Step 2; Locate 1; Walk; Start 15; Step 3; Start 22; Step 1; Locate 1; Start 1;
 Step 3; Start 29; Step 1; Locate 1; Walk; Step 14; Fast 23; Start 1; Fast 9; Step 1; Fast 113; Step 22;
 Start 92; Step 2; Locate 1; Walk; Start 15; Step 3; Start 22; Step 1; Locate 1; Start 1; Step 3; Start 29;
 Step 1; Locate 1; Walk; Step 14; Fast 23; Long 1; Fast 31; Descend; Fast 86; Locate 1; Fast 37; Step 2;
 Locate 1; Walk; Start 15; Step 3; Start 22; Step 1; Locate 1; Start 1; Step 3; Start 29; Step 1; Locate 1; Walk;
 Step 14; Long 1; Fast 22; Start 1; Fast 9; Long 1; Fast 122; Step 22; Start 92; Step 2; Locate 1; Walk;
 Start 15; Step 3; Start 22; Step 1; Locate 1; Start 1; Step 3; Start 29; Step 1; Locate 1; Walk; Step 14;
 Fast 23; Long 1; Fast 47; Place; Fast 92; Step 2; Locate 1; Walk; Start 15; Step 3; Start 22; Step 1; Locate 1;
 Start 1; Step 3; Start 29; Step 1; Locate 1; Walk; Step 14; Fast 23; Start 1; Fast 9; Step 1; Fast 132; Step 22;
 Start 92; Step 2; Locate 1; Walk; Start 15; Step 3; Start 22; Step 1; Locate 1; Start 1; Step 3; Start 29;
 Step 1; Locate 1; Walk; Step 14; Fast 23; Step 1; Fast 63; Descend; Fast 124; Step 2; Locate 1; Walk; Start 15;
 Step 3; Start 22; Step 1; Locate 1; Start 1; Step 3; Start 29; Step 1; Locate 1; Walk; Step 14; Fast 23;
 Start 1; Fast 9; Step 1; Fast 142; Step 22; Start 92; Step 2; Locate 1; Walk; Start 15; Step 3; Start 22;
 Step 1; Locate 1; Start 1; Step 3; Start 29; Step 1; Locate 1; Walk; Step 14; Fast 23; Step 1; Fast 55; Descend;
 Fast 124; Step 2; Locate 1; Walk; Start 15; Step 3; Start 22; Step 1; Locate 1; Start 1; Step 3; Start 29;
 Step 1; Locate 1; Walk; Step 14; Fast 23; Long 1; Fast 9; Step 1; Fast 152; Step 22; Fast 248; Long 1; Fast 329;
 Step 3; Start 1; Fast 9; Step 1; Fast 96; Absorb; Fast 14; Start 1; Step 2; Start 2; Sweep; Start 5; Sweep;
 Start 5; Sweep; Start 5; Sweep; Start 6; Sweep; Start 5; Sweep; Start 2; Descend; Start 9; Step 22; Start 6;
 Sweep; Start 2; Step 4; Fast 6; Step 1; Chain; Step 5; Start 8; Sweep; Start 3; Descend; Start 8; Step 2; Chain;
 Join; Fast 931; Start 8; Step 3; Descend; Step 1; Fast 8; Step 23; Start 1; Fast 1; Child; Step 2; Locate 3;
 Walk; Absorb; Join; Fast 1500; Step 1; Fast 14; Step 23; Start 6; Sweep; Start 2; Descend; Start 10; Step 1;
 Chain; Step 5; Start 22; Fast 568; Frame 1; Fast 951; Child; Start 3; Sweep; Start 4; Descend; Fast 37; Step 3;
 Start 1; Step 3; Locate 2; Walk; Step 2; Locate 3; Walk; Absorb; Pair; Step 6; Chain; Step 13; Chain; Join;
 Descend; Start 8; Walk; Fast 1401; Long 1; Fast 365; Step 3; Place; Fast 1768; Step 3; Start 1; Fast 8; Step 1;
 Fast 17; Absorb; Fast 14; Step 22; Fast 1043; Place; Fast 627; Step 3; Start 1; Step 1; Locate 2; Walk; Step 17;
 Start 1; Sweep; Start 3; Descend; Fast 708; Step 1; Fast 1091; Step 3; Start 1; Fast 8; Long 1; Fast 62; Absorb;
 Fast 14; Step 22; Fast 1723; Long 1; Fast 44; Step 3; Start 1; Step 1; Locate 2; Walk; Step 17; Start 1; Sweep;
 Start 3; Step 1; Fast 17; Place; Fast 597; Step 1; Fast 1159; Chain; Fast 2; Step 3; Start 1; Fast 8; Step 1;
 Fast 107; Absorb; Fast 14; Step 22; Fast 1741; Chain; Fast 2; Step 3; Start 1; Step 1; Locate 2; Walk; Step 17;
 Start 1; Sweep; Start 3; Step 1; Fast 48; Place; Fast 272; Place; Fast 1130; Step 1; Fast 19; Child; Start 1;
 Fast 8; Long 1; Fast 103; Absorb; Fast 14; Step 22; Fast 1768; Step 3; Start 1; Step 1; Locate 2; Walk; Step 17;
 Start 1; Sweep; Start 3; Long 1; Fast 66; Place; Fast 993; Long 1; Fast 774; Step 3; Start 1; Fast 8; Step 1;
 Fast 92; Absorb; Fast 14; Step 22; Fast 295; Place; Fast 337; Step 1; Fast 1060; Step 3; Start 1; Step 1;
 Locate 2; Walk; Step 17; Start 1; Sweep; Start 3; Step 1; Fast 84; Place; Fast 273; Place; Fast 1043; Long 1;
 Fast 354; Step 3; Start 1; Fast 8; Long 1; Fast 186; Absorb; Fast 14; Step 22; Fast 214; Locate 1; Fast 394;
 Long 1; Fast 4; Step 1; Fast 38; Long 1; Fast 720; Step 1; Fast 155; Front; Fast 64; Step 3; Start 1; Step 1;
 Locate 2; Walk; Step 17; Start 1; Sweep; Start 3; Step 1; Fast 89; Place; Fast 273; Place; Fast 1150; Child;
 Start 1; Fast 8; Jump 1; Fast 168; Absorb; Fast 14; Step 22; Fast 227; Long 1; Fast 1515; Chain; Fast 2; Step 3;
 Start 1; Step 1; Locate 2; Walk; Step 17; Start 1; Sweep; Start 3; Long 1; Fast 120; Place; Fast 171; Step 1;
 Fast 831; Long 1; Fast 387; Long 1; Fast 376; Step 3; Start 1; Fast 8; Step 1; Fast 150; Absorb; Fast 14;
 Step 22; Fast 1545; Front; Fast 64; Step 3; Start 1; Step 1; Locate 2; Walk; Step 17; Start 1; Sweep; Start 3;
 Step 1; Fast 138; Place; Fast 636; Long 1; Fast 1092; Step 1; Fast 38; Step 3; Start 1; Fast 8; Jump 1;
 Fast 160; Absorb; Fast 14; Step 22; Fast 267; Long 1; Fast 1500; Step 3; Start 1; Step 1; Locate 2; Walk;
 Step 17; Start 1; Sweep; Start 3; Step 1; Fast 156; Place; Fast 1520; Child; Start 1; Fast 8; Step 1; Fast 170;
 Absorb; Fast 14; Step 22; Fast 1520; Child; Start 1; Step 1; Locate 2; Walk; Step 17; Start 1; Sweep; Start 3;
 Jump 1; Fast 162; Place; Fast 1424; Long 1; Fast 95; Child; Start 1; Fast 8; Step 1; Fast 194; Absorb; Fast 14;
 Step 22; Fast 1044; Place; Fast 379; Child; Start 1; Step 1; Locate 2; Walk; Step 17; Start 1; Sweep; Start 3;
 Step 1; Fast 192; Place; Fast 1768; Step 3; Start 1; Fast 8; Step 1; Fast 253; Absorb; Fast 14; Step 22;
 Fast 238; Frame 1; Fast 319; Step 1; Fast 1209; Step 3; Start 1; Step 1; Locate 2; Walk; Step 17; Start 1;
 Sweep; Start 3; Step 1; Fast 210; Descend; Fast 1081; Place; Fast 600; Chain; Fast 2; Step 3; Start 1; Fast 8;
 Jump 1; Fast 228; Absorb; Fast 14; Step 22; Fast 1768; Step 3; Start 1; Step 1; Locate 2; Walk; Step 17;
 Start 1; Sweep; Start 3; Step 1; Fast 215; Place; Fast 1448; Step 1; Fast 57; Pair; Fast 250; Step 3; Start 1;
 Fast 8; Step 1; Fast 238; Absorb; Fast 14; Step 22; Fast 1654; Step 1; Fast 86; Chain; Fast 2; Step 3; Start 1;
 Step 1; Locate 2; Walk; Step 17; Start 1; Sweep; Start 3; Step 1; Fast 246; Place; Fast 227; Step 1; Fast 765;
 Long 1; Fast 567; Front; Fast 64; Step 3; Start 1; Fast 8; Step 1; Fast 187; Frame 1; Fast 88; Absorb; Fast 14;
 Step 22; Fast 272; Step 1; Fast 1175; Step 1; Fast 71; Child; Start 1; Step 1; Locate 2; Walk; Step 17; Start 1;
 Sweep; Start 3; Jump 1; Fast 264; Place; Fast 735; Pair; Fast 996; Chain; Fast 2; Step 3; Start 1; Fast 8;
 Step 1; Fast 286; Absorb; Fast 14; Step 22; Fast 1043; Step 1; Fast 699; Chain; Fast 2; Step 3; Start 1; Step 1;
 Locate 2; Walk; Step 17; Start 1; Sweep; Start 3; Step 1; Fast 269; Place; Fast 272; Place; Fast 1150; Child;
 Start 1; Fast 8; Jump 1; Fast 317; Absorb; Fast 14; Step 22; Fast 1768; Step 3; Start 1; Step 1; Locate 2; Walk;
 Step 17; Start 1; Sweep; Start 3; Jump 1; Fast 18; Frame 1; Fast 281; Place; Fast 278; Place; Fast 673; Long 1;
 Fast 476; Child; Start 1; Fast 8; Step 1; Fast 362; Absorb; Fast 14; Step 22; Fast 564; Frame 1; Fast 957;
 Child; Start 1; Step 1; Locate 2; Walk; Step 17; Start 1; Sweep; Start 3; Step 1; Fast 306; Place; Fast 1742;
 Chain; Fast 2; Step 3; Start 1; Fast 8; Step 1; Fast 365; Absorb; Fast 14; Step 22; Fast 278; Place; Fast 1110;
 Frame 1; Fast 121; Descend; Fast 39; Chain; Fast 2; Step 3; Start 1; Step 1; Locate 2; Walk; Step 17; Start 1;
 Sweep; Start 3; Step 1; Fast 336; Descend; Fast 1081; Place; Fast 600; Chain; Fast 2; Step 3; Start 1; Fast 8;
 Step 1; Fast 354; Absorb; Fast 14; Step 22; Fast 609; Long 1; Fast 16; Frame 1; Fast 427; Place; Fast 601;
 Chain; Fast 2; Step 3; Start 1; Step 1; Locate 2; Walk; Step 17; Start 1; Sweep; Start 3; Jump 1; Fast 341;
 Descend; Fast 579; Step 1; Fast 455; Long 1; Fast 719; Long 1; Fast 44; Step 3; Start 1; Fast 8; Jump 1;
 Fast 378; Absorb; Fast 14; Step 22; Fast 1768; Step 3; Start 1; Step 1; Locate 2; Walk; Step 17; Start 1; Sweep;
 Start 3; Jump 1; Fast 372; Place; Fast 277; Place; Fast 1150; Child; Start 1; Fast 8; Jump 1; Fast 416; Absorb;
 Fast 14; Step 22; Fast 998; Long 1; Fast 425; Step 1; Fast 95; Child; Start 1; Step 1; Locate 2; Walk; Step 17;
 Start 1; Sweep; Start 3; Jump 1; Fast 390; Descend; Fast 1552; Child; Start 1; Fast 8; Jump 1; Fast 419; Absorb;
 Fast 14; Step 22; Fast 1018; Long 1; Fast 724; Chain; Fast 2; Step 3; Start 1; Step 1; Locate 2; Walk; Step 17;
 Start 1; Sweep; Start 3; Jump 1; Fast 318; Step 1; Fast 89; Place; Fast 227; Long 1; Fast 44; Long 1; Fast 776;
 Place; Fast 228; Frame 1; Fast 158; Descend; Fast 37; Chain; Fast 2; Step 3; Start 1; Fast 8; Step 1; Fast 408;
 Absorb; Fast 14; Step 22; Fast 694; Step 1; Fast 313; Step 1; Fast 511; Child; Start 1; Step 1; Locate 2; Walk;
 Step 17; Start 1; Sweep; Start 3; Step 1; Fast 426; Place; Fast 1352; Long 1; Fast 167; Child; Start 1; Fast 8;
 Step 1; Fast 447; Step 1; Fast 23; Absorb; Fast 14; Step 22; Fast 1380; Long 1; Fast 139; Child; Start 1;
 Step 1; Locate 2; Walk; Step 17; Start 1; Sweep; Start 3; Step 1; Fast 444; Place; Fast 642; Step 1; Fast 417;
 Place; Fast 601; Chain; Fast 2; Step 3; Start 1; Fast 8; Step 1; Fast 449; Absorb; Fast 14; Step 22; Fast 227;
 Long 1; Fast 1515; Chain; Fast 2; Step 3; Start 1; Step 1; Locate 2; Walk; Step 17; Start 1; Sweep; Start 3;
 Step 1; Fast 450; Place; Fast 1407; Long 1; Fast 162; Descend; Fast 37; Chain; Fast 2; Step 4; Fast 8; Step 1;
 Fast 491; Absorb; Fast 14; Step 22; Fast 194; Long 1; Fast 854; Place; Fast 211; Long 1; Fast 389; Chain;
 Fast 2; Step 3; Start 1; Step 1; Locate 2; Walk; Step 17; Start 1; Sweep; Start 3; Jump 1; Fast 467; Place;
 Fast 1741; Chain; Fast 2; Step 3; Start 1; Fast 8; Step 1; Fast 376; Sweep; Fast 60; Frame 1; Fast 88; Absorb;
 Fast 14; Step 22; Fast 1520; Child; Start 1; Step 1; Locate 2; Walk; Step 17; Start 1; Sweep; Start 3; Jump 1;
 Fast 498; Place; Fast 1530; Descend; Fast 38; Chain; Fast 2; Step 3; Start 1; Fast 8; Step 1; Fast 481; Absorb;
 Fast 14; Long 1; Fast 10; Step 1; Fast 6; Step 1; Fast 6; Step 1; Fast 6; Step 1; Fast 6; Step 1; Fast 6;
 Step 1; Fast 6; Step 1; Fast 6; Step 1; Fast 6; Step 1; Fast 6; Step 1; Fast 6; Step 1; Fast 6; Sweep; Locate 1;
 Fast 5; Step 1; Fast 6; Step 1; Fast 6; Locate 1; Fast 19; Step 1; Fast 6; Sweep; Locate 1; Fast 5; Sweep;
 Step 1; Fast 6; Step 1; Fast 6; Sweep; Step 1; Fast 6; Step 1; Fast 6; Step 1; Fast 6; Step 1; Fast 6; Step 1;
 Fast 6; Step 1; Fast 6; Step 1; Fast 7; Step 1; Fast 6; Sweep; Start 3; Descend; Step 1; Fast 8; Step 22;
 Frame 1; Fast 5; Sweep; Start 3; Step 2; Long 1; Fast 19; Step 1; Chain; Step 5; Place; Fast 1; Step 1; Descend;
 Step 1; Fast 8; Step 23; Start 1; Fast 1; Child; Step 4; Locate 3; Walk; Absorb; Step 1; Fast 10; Jump 1;
 Step 1; Locate 1; Walk; Step 8; Locate 2; Walk; Step 2; Locate 3; Walk; Absorb; Pair; Step 10; Chain; Join;
 Descend; Fast 8; Step 23; Walk; Fast 42; Front; Fast 14; Chain; Fast 5; Place; Fast 1; Step 23; Walk; Fast 23;
 Front; Fast 14; Chain; Fast 5; Cross; Step 2; Locate 3; Walk; Step 1; Absorb; Pair; Step 24; Walk; Step 23;
 Walk; Fast 80; Front; Fast 16; Chain; Fast 5; Cross; Place; Fast 1; Step 23; Walk; Fast 42; Front; Fast 11;
 Chain; Fast 5; Cross; Step 2; Locate 3; Walk; Step 1; Absorb; Pair; Step 2; Child; Jump 1; Step 1; Locate 3;
 Walk; Jump 1; Step 1; Jump 1; Step 1; Locate 3; Walk; Absorb; Join; Jump 1; Step 21; Walk; Step 23; Walk;
 Fast 22; Descend; Fast 15; Chain; Fast 5; Cross; Place; Fast 1; Step 23; Walk; Fast 23; Descend; Fast 11; Chain;
 Fast 5; Cross; Step 2; Locate 3; Walk; Step 1; Absorb; Pair; Step 24; Walk; Step 23; Walk; Fast 42; Descend;
 Step 1; Fast 14; Chain; Fast 5; Cross; Place; Fast 1; Step 23; Walk; Fast 1; Child; Cross; Step 2; Locate 3;
 Walk; Step 1; Absorb; Pair; Step 2; Child; Place; Fast 1; Step 23; Walk; Fast 23; Front; Fast 11; Chain; Fast 5;
 Cross; Place; Fast 1; Step 23; Walk; Fast 1; Child; Cross; Step 2; Locate 3; Walk; Step 1; Absorb; Pair;
 Step 24; Walk; Step 23; Walk; Fast 42; Front; Fast 11; Chain; Fast 5; Cross; Place; Fast 1; Step 23; Walk;
 Step 4; Locate 1; Sweep; Locate 2; Walk; Front; Step 2; Locate 2; Walk; Step 1; Locate 2; Walk; Step 2; Chain;
 Step 6; Fast 8; Step 1; Fast 8; Step 1; Fast 8; Step 1; Fast 9; Step 1; Fast 6; Step 3; Locate 3; Walk; Step 1;
 Absorb; Pair; Step 6; Locate 1; Sweep; Locate 2; Walk; Front; Step 2; Locate 2; Walk; Step 1; Locate 2; Walk;
 Step 4; Locate 2; Walk; Step 1; Chain; Jump 1; Step 4; Long 1; Fast 7; Jump 1; Step 2; Jump 1; Step 3; Locate 3;
 Walk; Absorb; Join; Jump 1; Long 1; Locate 1; Sweep; Locate 2; Walk; Descend; Fast 9; Step 3; Long 1; Step 1;
 Locate 2; Walk; Jump 1; Chain; Join; Jump 1; Step 21; Fast 218; Frame 1; Fast 837; Place; Fast 388; Descend;
 Fast 37; Chain; Fast 523; Descend; Fast 720; Absorb; Fast 258; Long 1; Fast 536; Descend; Fast 64; Step 4;
 Fast 8; Jump 1; Fast 505; Absorb; Fast 14; Step 22; Fast 272; Descend; Fast 326; Absorb; Fast 253; Frame 1;
 Fast 55; Descend; Fast 411; Child; Fast 532; Descend; Fast 309; Descend; Fast 332; Absorb; Fast 809; Descend;
 Fast 37; Chain; Fast 2; Step 4; Fast 8; Step 1; Fast 16; Long 1; Fast 488; Absorb; Fast 14; Child; Place;
 Fast 222; Long 1; Fast 55; Place; Fast 1032; Long 1; Fast 117; Child; Fast 375; Frame 1; Fast 199; Descend;
 Fast 328; Place; Fast 992; Long 1; Fast 167; Descend; Fast 64; Step 4; Fast 8; Step 1; Fast 511; Absorb;
 Fast 14; Step 22; Fast 296; Place; Fast 1150; Child; Fast 470; Sweep; Fast 81; Place; Fast 664; Absorb;
 Fast 785; Child; Step 1; Fast 8; Step 1; Fast 499; Absorb; Fast 14; Child; Step 1; Fast 8; Jump 1; Fast 34].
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
