(* lin3yb7_w_yb1_grow5 (stage lin3yb1): THE GROWTH OF THE ROWS FOR A LAST VISIT UP TO SIX LATER THAN THE LAST TURN, and lin3yb7_w_xy1_line4.rows4 there.
   Copy of lin3yb1_grow3.grow_ownC and rows4 with QE <= Q + 6 for QE <= Q + 1; made by work/lin3yb1/gen_grow5.py.  No level, no step bound. *)
From L3 Require lin3yb1_grow3 lin3yb7_w_yb1_line3 lin3yb7_w_xy1_line4 lin3yb7_w_xy1_ckind.
From L3 Require lin3yb1_grow2.
From L3 Require lin3yb1_grow lin3xf3_ofree lin3e35_kap lin3yb1_date lin3yb1_own lin3yb1_cover lin3ex6u_y01h_free lin3ex6u_y01h_rows lin3e565_tail lin3h92_meter lin3e35_kap.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e221_loop lin3ex6u_y01h_free.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation Fl := lin3yb1_date.Fl.
(* one more date in every row *)
Local Close Scope Z_scope.
Local Open Scope nat_scope.
Theorem grow_own6 n z CR QE : level n=z+7 -> 9<=level n -> lin3yb1_date.topDatesL (level n) (lin3yb1_own.rootM (level n)) ->
 lin3yb1_own.rootC (level n)<=CR<=S (lin3yb1_own.rootC (level n)) -> lin3h92_meter.lastTurnL (level n)<=QE<=6+lin3h92_meter.lastTurnL (level n) ->
 let k:=level n in let m:=lin3yb1_own.rootM (level n) in
 lin3xf3_ofree.growthO (Z.of_nat (lin3e35_kap.P0K k)) (k-6) (Z.of_nat CR) (Z.of_nat QE) (Z.of_nat m) (Z.of_nat (lin3ex6u_y01h_rows.dt2 (lin3yb1_date.h2 k m) (lin3yb1_date.s2 k m)))
  (fun j=>Z.of_nat (lin3ex6u_y01h_rows.dt (lin3yb1_date.hf k m) (lin3yb1_date.sf k m) j)) (fun j=>(Z.of_nat (lin3ex6u_y01h_rows.Mf (lin3yb1_date.h2 k m) (lin3yb1_date.hf k m) j)+1)%Z).
Proof.
 intros Kz K9 Tp Hc Hq. cbv zeta. set (k:=level n) in *. set (m:=lin3yb1_own.rootM k) in *. set (F:=4^(5+z)).
 pose proof (lin3yb1_own.own_band n z Kz K9) as (B1 & B2 & B3 & B4 & B5 & B6). fold k F in B1,B2,B3,B4,B5,B6. pose proof (lin3yb1_own.own_eq n z Kz K9) as Ec. fold k m in Ec.
 set (C:=lin3yb1_own.rootC k) in *. set (Q:=lin3h92_meter.lastTurnL k) in *. set (p:=lin3e35_kap.P0K k) in *.
 pose proof (lin3yb1_date.Lo_top k m K9 Tp) as Lo. pose proof (lin3yb1_date.date_dead k m) as De.
 set (U:=lin3yb1_date.lU k m) in *. set (D:=lin3yb1_date.lM k m) in *.
 assert (D0:D 0=S m) by reflexivity.
 assert (Nx:forall i,D (S i)*4+9<=U i \/ U i<9).
 { intro i. unfold D. rewrite lin3yb1_date.dead_S. unfold lin3e565_tail.thirdLength. fold U. pose proof (Nat.Div0.mul_div_le (U i-9) 4). lia. }
 assert (Sm:forall i,i+5<=k -> D i<=S m).
 { induction i as [|i IH];intro I;[lia|]. specialize (IH ltac:(lia)). pose proof (De i) as E. fold U D in E. destruct (Nx i) as [N|N];[lia|]. pose proof (Lo i ltac:(lia)). pose proof (lin3yb1_date.Fl_low (k-5-i)). lia. }
 pose proof (lin3yb1_grow.grow_rows k (Z.of_nat p) (fun i=>Z.of_nat (U i)) (fun i=>Z.of_nat (D i)) ltac:(lia)) as Gr.
 specialize (Gr (fun i I=>proj1 (Nat2Z.inj_le _ _) (Lo i I)) (fun i _=>proj1 (Nat2Z.inj_le _ _) (De i))).
 specialize (Gr ltac:(intros i I;destruct (Nx i) as [N|N];[lia|pose proof (Lo i ltac:(lia));pose proof (lin3yb1_date.Fl_low (k-5-i));lia]) ltac:(intros i I;pose proof (Sm i I);lia)).
 specialize (Gr (k-5) 0 ltac:(lia)).
 pose proof (lin3yb1_grow3.more_rows (Z.of_nat p) (fun j=>Z.of_nat (U (S j))) (fun j=>Z.of_nat (D (S j))) (k-5) ltac:(lia) 0) as Mo.
 pose proof (lin3yb1_date.two_date k m K9 Tp) as E2. fold U in E2. rewrite E2.
 assert (Eg:forall a i,i+a<=S (k-6) -> growS (Z.of_nat p) (fun j=>Z.of_nat (lin3ex6u_y01h_rows.dt (lin3yb1_date.hf k m) (lin3yb1_date.sf k m) j)) (fun j=>(Z.of_nat (lin3ex6u_y01h_rows.Mf (lin3yb1_date.h2 k m) (lin3yb1_date.hf k m) j)+1)%Z) i a=
   growS (Z.of_nat p) (fun j=>Z.of_nat (U (S j))) (fun j=>(Z.of_nat (D (S j))+1)%Z) i a).
 { induction a as [|a IH];intros i I;[reflexivity|]. cbn [growS]. rewrite (IH (S i) ltac:(lia)),(lin3yb1_date.row_date k m K9 Tp i ltac:(lia)),lin3yb1_date.row_dead. reflexivity. }
 unfold lin3xf3_ofree.growthO. rewrite (Eg (S (k-6)) 0 (le_n _)). replace (S (k-6)) with (k-5) by lia. clear Eg.
 pose proof (lin3yb1_grow.size_pow (Z.of_nat p) (S (k-5))) as St. pose proof (lin3yb1_grow.size_pow (Z.of_nat p) 0) as S0.
 pose proof (Lo 0 ltac:(lia)) as L0. fold U in L0. pose proof (De 0) as DU. fold U D in DU. rewrite D0 in DU.
 replace (k-5-0) with (k-5) in * by lia. apply Nat2Z.inj_le in L0. rewrite lin3yb1_grow.Fl_pow in *.
 replace (0+(k-5)) with (k-5) in Gr,Mo by lia.
 assert (Ez:Z.of_nat F=(64*4^Z.of_nat (k-5))%Z).
 { unfold F. rewrite Nat2Z.inj_pow. replace (Z.of_nat (5+z)) with (3+Z.of_nat (k-5))%Z by lia. rewrite Z.pow_add_r by lia. reflexivity. }
 replace (Z.of_nat (S (k-5))+1)%Z with (Z.of_nat (k-5)+2)%Z in St by lia.
 change (Z.of_nat 0+1)%Z with 1%Z in *. change (Z.of_nat 0+2)%Z with 2%Z in *. change (4^1)%Z with 4%Z in *. rewrite Z.pow_add_r in St,Gr,Mo by lia. change (4^2)%Z with 16%Z in St,Gr,Mo. change (Z.of_nat 0+1)%Z with 1%Z in *. change (Z.of_nat 0+2)%Z with 2%Z in *. change (4^1)%Z with 4%Z in *. change (4^2)%Z with 16%Z in *.
 clearbody F U D C Q p m. revert Mo Gr St S0 L0 DU B1 B2 B3 B4 B5 B6 Ez Ec Hc Hq. generalize (growS (Z.of_nat p) (fun j=>Z.of_nat (U (S j))) (fun j=>(Z.of_nat (D (S j))+1)%Z) 0 (k-5)) (growS (Z.of_nat p) (fun j=>Z.of_nat (U (S j))) (fun j=>Z.of_nat (D (S j))) 0 (k-5)) (sizeZ (Z.of_nat p) (S (k-5))) (sizeZ (Z.of_nat p) 0) (4^Z.of_nat (k-5))%Z (lin3yb1_own.rootT k).
 clearbody k. clear. intros g1 g s8 s0 q t Mo Gr St S0 L0 DU B1 B2 B3 B4 B5 B6 Ez Ec Hc Hq. unfold growB.
 set (u:=Z.of_nat (U 0)) in *. clearbody u. set (W:=(24*Z.of_nat p+56)%Z) in *.
 assert (Q1:(1<=q)%Z) by lia. assert (W1:(56<=W)%Z) by (unfold W;lia).
 assert (M1:(100*Z.of_nat m<=5312*q)%Z) by lia.
 assert (Tm:(3*((Z.of_nat m+2-u)*(s0+3))+(u-(52*q-3))*(4*W+1)<=(2*q+5)*(4*W+1))%Z).
 { replace (3*((Z.of_nat m+2-u)*(s0+3)))%Z with ((Z.of_nat m+2-u)*(4*W+1))%Z by (rewrite (Z.mul_comm 3),<-Z.mul_assoc;f_equal;lia). rewrite <-Z.mul_add_distr_r. apply Z.mul_le_mono_nonneg_r;lia. }
 assert (Rt:(3*((Z.of_nat QE+1-Z.of_nat CR)*(8*Z.of_nat p+16+3))<=(8*q+4)*(W+1))%Z).
 { replace (3*((Z.of_nat QE+1-Z.of_nat CR)*(8*Z.of_nat p+16+3)))%Z with ((Z.of_nat QE+1-Z.of_nat CR)*(W+1))%Z by (unfold W;ring). apply Z.mul_le_mono_nonneg_r;lia. }
 replace (4*W+1)%Z with (4*W+1)%Z in Gr by reflexivity.
 replace ((2*q+5)*(4*W+1))%Z with (8*(q*W)+2*q+20*W+5)%Z in Tm by ring. replace ((8*q+4)*(W+1))%Z with (8*(q*W)+8*q+4*W+4)%Z in Rt by ring.
 replace (2*((q*16-16)*W))%Z with (32*(q*W)-32*W)%Z in Gr,Mo by ring. replace (q*16*W)%Z with (16*(q*W))%Z in St by ring.
 assert (QW:(W<=q*W)%Z) by (rewrite <-(Z.mul_1_l W) at 1;apply Z.mul_le_mono_nonneg_r;lia).
 assert (QQ:(56*q<=q*W)%Z) by (rewrite (Z.mul_comm 56);apply Z.mul_le_mono_nonneg_l;lia).
 assert (Pw:(24*Z.of_nat p+56=W)%Z) by reflexivity. clearbody W.
 assert (Qb:(Z.of_nat QE<=300*q+300)%Z) by lia.
 clear B1 B2 B3 B4 B5 B6 Ez Ec Hc Hq DU L0.
 revert M1 Qb Mo Gr St S0 Tm Rt QW QQ Pw W1 Q1. generalize (q*W)%Z ((u-(52*q-3))*(4*W+1))%Z ((Z.of_nat m+2-u)*(s0+3))%Z ((Z.of_nat QE+1-Z.of_nat CR)*(8*Z.of_nat p+16+3))%Z.
 clear. intros. lia.
Qed.
From L3 Require lin3e9_unit lin3e584_row lin3ex6_open lin3h17_e546_gate lin3h05_origin lin3e227_upper lin3e573_order lin3e257_measured lin3h15_e504_hist lin3h92_meter lin3f27_link lin3f27_fold lin3x03_tape lin3x03_mid lin3x32_frame lin3x07_site lin3x10_leanroot lin3x31_empty lin3h68_root lin3ya3_z_xs4_line lin3ya7_exit lin3ya7_step lin3ya7_rest lin3xg2_level lin3xw5_facts lin3xw5_cover lin3xw5_use lin3ya1_rung lin3ex1_levels lin3yb1_grow lin3yb1_own lin3yb1_root lin3yb1_cover.
From L3 Require lin3yb1_line lin3yb1_kind lin3yb1_kind2 lin3yb1_rows2 lin3yb1_step2 lin3yb1_low lin3yb1_grow2 lin3yb1_date lin3xf3_ofree lin3ya3_rows lin3ya7_third.
From L3 Require lin3yb7_w_yb1_ckind lin3yb1_grow3 lin3yb1_line2 lin3xx2_rest lin3xx2_cover lin3ya9_lcover lin3ya1_cond.
From L3 Require lin3yb7_w_yb1_line3 lin3yb7_w_xy1_ckind.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation rootM := lin3yb1_own.rootM.
Local Notation rootS := lin3yb1_root.rootS.
Local Notation rowsGiven := lin3ya7_rest.rowsGiven.
Local Notation ownGap4 := lin3yb7_w_xy1_line4.ownGap4.
Local Notation own4_dec := lin3yb7_w_xy1_line4.own4_dec.
Local Notation own_off := lin3yb7_w_xy1_line4.own_off.
Section Level.
Variable N : nat.
Local Notation k := (level N).
Local Notation Q := (lastTurnL (level N)).
Hypothesis K9 : 9<=k.
Hypothesis K41 : k mod 4=1.
Theorem rows6 QE : Q<=QE<=6+Q -> rowsGiven N (rootM k) (rootS k) QE \/ ownGap4 k.
Proof.
 intro Hq. destruct (own4_dec k) as [G|NG];[right;exact G|left]. destruct (own_off k K9 NG) as (Tp & NT & Ro & c & CM & Sz & Ti).
 destruct (lin3yb1_line.split_z N K9 K41) as (z & EN & Z1 & Kz). pose proof (lin3yb1_root.start_range N _ Kz K9 K41) as Sr. pose proof (lin3yb1_own.own_early N _ Kz K9) as Er. pose proof (lin3yb1_own.own_eq N _ Kz K9) as Ec.
 exact (lin3yb7_w_xy1_ckind.rows_offC N (rootM k) c (conj K9 (le_n _)) (lin3yb1_own.own_open N K9) (fun q H=>lin3yb1_own.own_limit N _ Kz K9 K41 q ltac:(lia)) Tp NT CM Sz Ti Ro
  (fun q H=>lin3yb1_own.own_room N _ Kz K9 K41 q ltac:(lia)) (rootS k) QE ltac:(lia) (grow_own6 N _ (rootS k) QE Kz K9 Tp Sr Hq)).
Qed.
End Level.
