(* lin3yb1_grow (stage lin3yb1, by hand): THE GROWTH OF THE LINE'S ROWS IS NEVER THE GAP.
   With the top dates 838, 207, 49 every date is at least Fl (k-5-i) = 52*4^(k-5-i) - 3 (lin3yb1_date.Lo_top), and the deadline of row two is m+1 <= 53.2*4^(k-5) + 2; the rows' visits past their date telescope,
   so the whole growth sum growthZ is under 8 T at the level's own root and last turn (MODEL: 1.49 T).
   grow_own : topDatesL k (rootM k) -> CR in C..C+1 -> QE in Q..Q+1 -> not GAP_grow.  No level, no step bound. *)
From L3 Require lin3yb1_date lin3yb1_own lin3yb1_cover lin3ex6u_y01h_free lin3ex6u_y01h_rows lin3e565_tail lin3h92_meter lin3e35_kap.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e221_loop lin3ex6u_y01h_free.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation Fl := lin3yb1_date.Fl.
Lemma Fl_pow e : Z.of_nat (Fl e)=52*4^Z.of_nat e-3.
Proof. induction e as [|e IH];[reflexivity|]. cbn [lin3yb1_date.Fl]. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia. Qed.
Lemma size_pow X i : 3*sizeZ X i+8=4^(Z.of_nat i+1)*(24*X+56).
Proof. induction i as [|i IH];[cbn [sizeZ];change (Z.of_nat 0+1) with 1;change (4^1) with 4;lia|]. cbn [sizeZ]. replace (Z.of_nat (S i)+1) with (Z.succ (Z.of_nat i+1)) by lia. rewrite Z.pow_succ_r by lia. lia. Qed.
(* one row: visits past the date, at a size W4 = 4^(i+2) W *)
Lemma one_row u l u' l' d' W4 s' : 0<=W4 -> l=4*l'+9 -> 0<=l' -> l'<=u' -> u'<=d' -> 4*d'<=u-9 -> 3*s'+8=4*W4 -> 3*d'+30<=4*W4 -> l<=u ->
 3*growB u' d' s'+(u'-l')*(4*W4+1)<=(u-l)*(W4+1)+24*W4.
Proof.
 intros W0 L L0 H1 H2 H3 Es Sm H4. unfold growB. assert (E:3*((d'-u')*(s'+3))=(d'-u')*(4*W4+1)) by (replace (3*((d'-u')*(s'+3))) with ((d'-u')*(3*s'+9)) by ring;f_equal;lia).
 assert (A:4*((d'-l')*(4*W4+1))<=(u-l)*(4*W4+1)) by (rewrite Z.mul_assoc;apply Z.mul_le_mono_nonneg_r;lia).
 assert (B:(d'-u')*(4*W4+1)+(u'-l')*(4*W4+1)=(d'-l')*(4*W4+1)) by ring.
 assert (D:4*(d'-l')<=u-l) by lia.
 assert (F:(d'-l')*(4*W4+1)<=(u-l)*(W4+1)).
 { pose proof (Z.mul_le_mono_nonneg_r _ _ W4 W0 D) as D1. replace ((d'-l')*(4*W4+1)) with (4*(d'-l')*W4+(d'-l')) by ring. replace ((u-l)*(W4+1)) with ((u-l)*W4+(u-l)) by ring. lia. }
 clear A. revert W0 E B F Es Sm. replace (3*(d'+(d'-u')*(s'+3)+3*s'+10)) with (3*d'+3*((d'-u')*(s'+3))+9*s'+30) by ring.
 generalize ((d'-u')*(s'+3)) ((d'-u')*(4*W4+1)) ((u'-l')*(4*W4+1)) ((d'-l')*(4*W4+1)) ((u-l)*(W4+1)). clear. intros. lia.
Qed.
Section Rows.
Variables (k:nat) (X:Z) (u d:nat->Z).
Local Notation W := (24*X+56).
Local Notation L i := (Z.of_nat (Fl (k-5-i))).
Hypothesis X0 : 0<=X.
Hypothesis Lo : forall i,(i+5<=k)%nat -> L i<=u i.
Hypothesis De : forall i,(i+5<=k)%nat -> u i<=d i.
Hypothesis Nx : forall i,(S i+5<=k)%nat -> 4*d (S i)<=u i-9.
Hypothesis Sm : forall i,(i+5<=k)%nat -> d i<=X.
Theorem grow_rows a : forall i,(i+a+5=k)%nat ->
 3*growS X (fun j=>u (S j)) (fun j=>d (S j)) i a<=(u i-L i)*(4^(Z.of_nat i+1)*W+1)+2*((4^(Z.of_nat (i+a)+2)-4^(Z.of_nat i+2))*W).
Proof.
 induction a as [|a IH];intros i E.
 - cbn [growS]. rewrite Nat.add_0_r,Z.sub_diag,Z.mul_0_l. pose proof (Lo i ltac:(lia)) as A. assert (P:0<=4^(Z.of_nat i+1)*W) by (apply Z.mul_nonneg_nonneg;[apply Z.pow_nonneg;lia|lia]).
   assert (0<=(u i-L i)*(4^(Z.of_nat i+1)*W+1)) by (apply Z.mul_nonneg_nonneg;lia). lia.
 - cbn [growS]. specialize (IH (S i) ltac:(lia)). replace (S i+a)%nat with (i+S a)%nat in IH by lia.
   replace (Z.of_nat (S i)+1) with (Z.of_nat i+2) in IH by lia. replace (Z.of_nat (S i)+2) with (Z.of_nat i+3) in IH by lia.
   pose proof (size_pow X (S i)) as Es. replace (Z.of_nat (S i)+1) with (Z.of_nat i+2) in Es by lia.
   assert (P2:4^(Z.of_nat i+2)=4*4^(Z.of_nat i+1)) by (replace (Z.of_nat i+2) with (Z.succ (Z.of_nat i+1)) by lia;rewrite Z.pow_succ_r by lia;reflexivity).
   assert (P3:4^(Z.of_nat i+3)=16*4^(Z.of_nat i+1)) by (replace (Z.of_nat i+3) with (Z.succ (Z.succ (Z.of_nat i+1))) by lia;rewrite !Z.pow_succ_r by lia;ring).
   assert (Pp:1<=4^(Z.of_nat i+1)) by (pose proof (Z.pow_pos_nonneg 4 (Z.of_nat i+1) ltac:(lia) ltac:(lia));lia).
   assert (Lk:L i=4*L (S i)+9) by (replace (k-5-i)%nat with (S (k-5-S i)) by lia;cbn [lin3yb1_date.Fl];lia).
   pose proof (one_row (u i) (L i) (u (S i)) (L (S i)) (d (S i)) (4^(Z.of_nat i+1)*W) (sizeZ X (S i))) as R.
   assert (Wp:W<=4^(Z.of_nat i+1)*W) by (rewrite <-(Z.mul_1_l W) at 1;apply Z.mul_le_mono_nonneg_r;[lia|exact Pp]). pose proof (Sm (S i) ltac:(lia)) as S1. pose proof (Lo i ltac:(lia)) as L1. pose proof (Lo (S i) ltac:(lia)) as L2. pose proof (De (S i) ltac:(lia)) as D2. pose proof (Nx i ltac:(lia)) as N1.
   rewrite P2,P3 in *. specialize (R ltac:(lia) Lk ltac:(lia) L2 D2 ltac:(lia) ltac:(lia) ltac:(lia) L1).
   revert IH R. replace (4*4^(Z.of_nat i+1)*W+1) with (4*(4^(Z.of_nat i+1)*W)+1) by ring. generalize (4^(Z.of_nat (i+S a)+2)) (4^(Z.of_nat i+1)) (growS X (fun j=>u (S j)) (fun j=>d (S j)) (S i) a) (growB (u (S i)) (d (S i)) (sizeZ X (S i))).
   intros G p g b IH R. replace (2*((G-4*p)*W)) with (2*((G-16*p)*W)+24*(p*W)) by ring. lia.
Qed.
End Rows.
Local Close Scope Z_scope.
Local Open Scope nat_scope.
Theorem grow_own n z CR QE : level n=z+7 -> 9<=level n -> lin3yb1_date.topDatesL (level n) (lin3yb1_own.rootM (level n)) ->
 lin3yb1_own.rootC (level n)<=CR<=S (lin3yb1_own.rootC (level n)) -> lin3h92_meter.lastTurnL (level n)<=QE<=S (lin3h92_meter.lastTurnL (level n)) ->
 ~lin3yb1_cover.GAP_grow (level n) (lin3yb1_own.rootM (level n)) CR QE.
Proof.
 intros Kz K9 Tp Hc Hq G. apply G. clear G. set (k:=level n) in *. set (m:=lin3yb1_own.rootM k) in *. set (F:=4^(5+z)).
 pose proof (lin3yb1_own.own_band n z Kz K9) as (B1 & B2 & B3 & B4 & B5 & B6). fold k F in B1,B2,B3,B4,B5,B6. pose proof (lin3yb1_own.own_eq n z Kz K9) as Ec. fold k m in Ec.
 set (C:=lin3yb1_own.rootC k) in *. set (Q:=lin3h92_meter.lastTurnL k) in *. set (p:=lin3e35_kap.P0K k) in *.
 pose proof (lin3yb1_date.Lo_top k m K9 Tp) as Lo. pose proof (lin3yb1_date.date_dead k m) as De.
 set (U:=lin3yb1_date.lU k m) in *. set (D:=lin3yb1_date.lM k m) in *.
 assert (D0:D 0=S m) by reflexivity.
 assert (Nx:forall i,D (S i)*4+9<=U i \/ U i<9).
 { intro i. unfold D. rewrite lin3yb1_date.dead_S. unfold lin3e565_tail.thirdLength. fold U. pose proof (Nat.Div0.mul_div_le (U i-9) 4). lia. }
 assert (Sm:forall i,i+5<=k -> D i<=S m).
 { induction i as [|i IH];intro I;[lia|]. specialize (IH ltac:(lia)). pose proof (De i) as E. fold U D in E. destruct (Nx i) as [N|N];[lia|]. pose proof (Lo i ltac:(lia)). pose proof (lin3yb1_date.Fl_low (k-5-i)). lia. }
 pose proof (grow_rows k (Z.of_nat p) (fun i=>Z.of_nat (U i)) (fun i=>Z.of_nat (D i)) ltac:(lia)) as Gr.
 specialize (Gr (fun i I=>proj1 (Nat2Z.inj_le _ _) (Lo i I)) (fun i _=>proj1 (Nat2Z.inj_le _ _) (De i))).
 specialize (Gr ltac:(intros i I;destruct (Nx i) as [N|N];[lia|pose proof (Lo i ltac:(lia));pose proof (lin3yb1_date.Fl_low (k-5-i));lia]) ltac:(intros i I;pose proof (Sm i I);lia)).
 specialize (Gr (k-5) 0 ltac:(lia)).
 pose proof (lin3yb1_date.two_date k m K9 Tp) as E2. fold U in E2. rewrite E2.
 assert (Eg:forall a i,i+a<=S (k-6) -> growS (Z.of_nat p) (fun j=>Z.of_nat (lin3ex6u_y01h_rows.dt (lin3yb1_date.hf k m) (lin3yb1_date.sf k m) j)) (fun j=>Z.of_nat (lin3ex6u_y01h_rows.Mf (lin3yb1_date.h2 k m) (lin3yb1_date.hf k m) j)) i a=
   growS (Z.of_nat p) (fun j=>Z.of_nat (U (S j))) (fun j=>Z.of_nat (D (S j))) i a).
 { induction a as [|a IH];intros i I;[reflexivity|]. cbn [growS]. rewrite (IH (S i) ltac:(lia)),(lin3yb1_date.row_date k m K9 Tp i ltac:(lia)),lin3yb1_date.row_dead. reflexivity. }
 unfold growthZ. rewrite (Eg (S (k-6)) 0 (le_n _)). replace (S (k-6)) with (k-5) by lia. clear Eg.
 pose proof (size_pow (Z.of_nat p) (S (k-5))) as St. pose proof (size_pow (Z.of_nat p) 0) as S0.
 pose proof (Lo 0 ltac:(lia)) as L0. fold U in L0. pose proof (De 0) as DU. fold U D in DU. rewrite D0 in DU.
 replace (k-5-0) with (k-5) in * by lia. apply Nat2Z.inj_le in L0. rewrite Fl_pow in *.
 replace (0+(k-5)) with (k-5) in Gr by lia.
 assert (Ez:Z.of_nat F=(64*4^Z.of_nat (k-5))%Z).
 { unfold F. rewrite Nat2Z.inj_pow. replace (Z.of_nat (5+z)) with (3+Z.of_nat (k-5))%Z by lia. rewrite Z.pow_add_r by lia. reflexivity. }
 replace (Z.of_nat (S (k-5))+1)%Z with (Z.of_nat (k-5)+2)%Z in St by lia.
 change (Z.of_nat 0+1)%Z with 1%Z in *. change (Z.of_nat 0+2)%Z with 2%Z in *. change (4^1)%Z with 4%Z in *. rewrite Z.pow_add_r in St,Gr by lia. change (4^2)%Z with 16%Z in St,Gr. change (Z.of_nat 0+1)%Z with 1%Z in *. change (Z.of_nat 0+2)%Z with 2%Z in *. change (4^1)%Z with 4%Z in *. change (4^2)%Z with 16%Z in *.
 clearbody F U D C Q p m. revert Gr St S0 L0 DU B1 B2 B3 B4 B5 B6 Ez Ec Hc Hq. generalize (growS (Z.of_nat p) (fun j=>Z.of_nat (U (S j))) (fun j=>Z.of_nat (D (S j))) 0 (k-5)) (sizeZ (Z.of_nat p) (S (k-5))) (sizeZ (Z.of_nat p) 0) (4^Z.of_nat (k-5))%Z (lin3yb1_own.rootT k).
 clearbody k. clear. intros g s8 s0 q t Gr St S0 L0 DU B1 B2 B3 B4 B5 B6 Ez Ec Hc Hq. unfold growB.
 set (u:=Z.of_nat (U 0)) in *. clearbody u. set (W:=(24*Z.of_nat p+56)%Z) in *.
 assert (Q1:(1<=q)%Z) by lia. assert (W1:(56<=W)%Z) by (unfold W;lia).
 assert (M1:(100*Z.of_nat m<=5312*q)%Z) by lia.
 assert (Tm:(3*((Z.of_nat m+1-u)*(s0+3))+(u-(52*q-3))*(4*W+1)<=(2*q+5)*(4*W+1))%Z).
 { replace (3*((Z.of_nat m+1-u)*(s0+3)))%Z with ((Z.of_nat m+1-u)*(4*W+1))%Z by (rewrite (Z.mul_comm 3),<-Z.mul_assoc;f_equal;lia). rewrite <-Z.mul_add_distr_r. apply Z.mul_le_mono_nonneg_r;lia. }
 assert (Rt:(3*((Z.of_nat QE+1-Z.of_nat CR)*(8*Z.of_nat p+16+3))<=(8*q+4)*(W+1))%Z).
 { replace (3*((Z.of_nat QE+1-Z.of_nat CR)*(8*Z.of_nat p+16+3)))%Z with ((Z.of_nat QE+1-Z.of_nat CR)*(W+1))%Z by (unfold W;ring). apply Z.mul_le_mono_nonneg_r;lia. }
 replace (4*W+1)%Z with (4*W+1)%Z in Gr by reflexivity.
 replace ((2*q+5)*(4*W+1))%Z with (8*(q*W)+2*q+20*W+5)%Z in Tm by ring. replace ((8*q+4)*(W+1))%Z with (8*(q*W)+8*q+4*W+4)%Z in Rt by ring.
 replace (2*((q*16-16)*W))%Z with (32*(q*W)-32*W)%Z in Gr by ring. replace (q*16*W)%Z with (16*(q*W))%Z in St by ring.
 assert (QW:(W<=q*W)%Z) by (rewrite <-(Z.mul_1_l W) at 1;apply Z.mul_le_mono_nonneg_r;lia).
 assert (QQ:(56*q<=q*W)%Z) by (rewrite (Z.mul_comm 56);apply Z.mul_le_mono_nonneg_l;lia).
 assert (Pw:(24*Z.of_nat p+56=W)%Z) by reflexivity. clearbody W.
 assert (Qb:(Z.of_nat QE<=300*q+300)%Z) by lia.
 clear B1 B2 B3 B4 B5 B6 Ez Ec Hc Hq DU L0.
 revert M1 Qb Gr St S0 Tm Rt QW QQ Pw W1 Q1. generalize (q*W)%Z ((u-(52*q-3))*(4*W+1))%Z ((Z.of_nat m+1-u)*(s0+3))%Z ((Z.of_nat QE+1-Z.of_nat CR)*(8*Z.of_nat p+16+3))%Z.
 clear. intros. lia.
Qed.
