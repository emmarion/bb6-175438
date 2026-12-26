(* lin3yb1_grow3 (stage lin3yb1): the growth sum with one more visit of EVERY row (the deadlines Mf + 1; row two m+2) is under 8 T at the level's own root and last turn: lin3yb1_grow2.grow_ownO plus the sizes of the rows once more.  No level, no step bound. *)
From L3 Require lin3yb1_grow2.
From L3 Require lin3yb1_grow lin3xf3_ofree lin3e35_kap lin3yb1_date lin3yb1_own lin3yb1_cover lin3ex6u_y01h_free lin3ex6u_y01h_rows lin3e565_tail lin3h92_meter lin3e35_kap.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e221_loop lin3ex6u_y01h_free.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation Fl := lin3yb1_date.Fl.
(* one more date in every row *)
Lemma more_rows X u d a : 0<=X -> forall i,3*growS X u (fun j=>d j+1) i a<=3*growS X u d i a+2*((4^(Z.of_nat (i+a)+2)-4^(Z.of_nat i+2))*(24*X+56)).
Proof.
 intro X0. induction a as [|a IH];intro i.
 - cbn [growS]. rewrite Nat.add_0_r,Z.sub_diag,Z.mul_0_l. lia.
 - cbn [growS]. specialize (IH (S i)). replace (S i+a)%nat with (i+S a)%nat in IH by lia. replace (Z.of_nat (S i)+2) with (Z.succ (Z.of_nat i+2)) in IH by lia. rewrite Z.pow_succ_r in IH by lia.
   pose proof (lin3yb1_grow.size_pow X (S i)) as Es. replace (Z.of_nat (S i)+1) with (Z.of_nat i+2) in Es by lia.
   assert (Pp:1<=4^(Z.of_nat i+2)) by (pose proof (Z.pow_pos_nonneg 4 (Z.of_nat i+2) ltac:(lia) ltac:(lia));lia).
   unfold growB. replace ((d i+1-u i)*(sizeZ X (S i)+3)) with ((d i-u i)*(sizeZ X (S i)+3)+(sizeZ X (S i)+3)) by ring.
   pose proof (Z.mul_le_mono_nonneg_r 1 (4^(Z.of_nat i+2)) (24*X+56) ltac:(lia) Pp) as Q.
   revert IH Es Q. generalize (4^(Z.of_nat (i+S a)+2)) (4^(Z.of_nat i+2)) (growS X u (fun j=>d j+1) (S i) a) (growS X u d (S i) a) ((d i-u i)*(sizeZ X (S i)+3)) (sizeZ X (S i)). intros G p g1 g2 b z IH Es Q.
   replace (2*((G-4*p)*(24*X+56))) with (2*((G-p)*(24*X+56))-6*(p*(24*X+56))) in IH by ring. lia.
Qed.
Local Close Scope Z_scope.
Local Open Scope nat_scope.
Theorem grow_ownC n z CR QE : level n=z+7 -> 9<=level n -> lin3yb1_date.topDatesL (level n) (lin3yb1_own.rootM (level n)) ->
 lin3yb1_own.rootC (level n)<=CR<=S (lin3yb1_own.rootC (level n)) -> lin3h92_meter.lastTurnL (level n)<=QE<=S (lin3h92_meter.lastTurnL (level n)) ->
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
 pose proof (more_rows (Z.of_nat p) (fun j=>Z.of_nat (U (S j))) (fun j=>Z.of_nat (D (S j))) (k-5) ltac:(lia) 0) as Mo.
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
