From L3 Require lin3e112_cls lin3e137_cnt lin3e20_zone lin3e221_loop lin3e223_place lin3e226_space lin3e35_kap lin3e41_tow lin3e584_plan lin3e584_row lin3e671_law lin3e687_row lin3e690_price lin3e699_guard lin3e705_end lin3f81_top lin3i25_band lin3i25_sizes lin3k_phi lin3v05_band lin3v05_end lin3v06_coarse lin3v17_cstep lin3v17_lsize lin3v19_hbot lin3v19_hchild.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e221_loop lin3e223_place lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e699_guard.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e223_place.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
From L3 Require Import lin3e699_guard lin3e671_law.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e137_cnt lin3e223_place lin3e35_kap lin3e705_end.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e137_cnt.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Lemma floor_arith (p F C q c zz ut:Z) :
 (0<=zz -> 0<=ut -> 0<=q -> 0<=C -> 0<=p ->
 3*p+11=368*F -> 1024*(zz+1)<=F ->
 73983*(C-2)+2000*(2*(zz+7)+158)<=2000*p ->
 35991*(q+1)+1000*(2*(zz+7)+129)<1000*p -> 1000*p<=35992*(q+2)+1000*(2*(zz+7)+132) ->
 184*F<=6*c+3*(zz+4)+22 -> c<=2*ut+8*q+45 ->
 4*(F*p)+42*F+4*p+6<=ut*(2*p+5)+(q-C+1)*(8*p+19))%Z.
Proof.
 intros Z0 U0 Q0 C0 P0 HF FL RH TH TL CN CU.
 assert (H1:(11973*p-24000*zz-4400000<=863784*ut)%Z) by lia.
 assert (H2:(1999000*p-148000000*zz-21500000000<=2662796136*(q-C))%Z) by lia.
 assert (QC:(0<=q-C)%Z) by lia.
 assert (PZ:(376832*zz<=3*p)%Z) by lia.
 assert (PB:(125000<=p)%Z) by lia.
 clear RH TH TL CN CU.
 set (d:=q-C) in *.
 assert (M1:(11973*(p*p)-24000*(zz*p)-4400000*p<=863784*(ut*p))%Z).
 { pose proof (Z.mul_le_mono_nonneg_r _ _ p P0 H1). lia. }
 assert (M2:(1999000*(p*p)-148000000*(zz*p)-21500000000*p<=2662796136*(d*p))%Z).
 { pose proof (Z.mul_le_mono_nonneg_r _ _ p P0 H2). lia. }
 assert (M3:(376832*(zz*p)<=3*(p*p))%Z).
 { pose proof (Z.mul_le_mono_nonneg_r _ _ p P0 PZ). lia. }
 assert (M4:(368*(F*p)=3*(p*p)+11*p)%Z).
 { assert (X:((3*p+11)*p=368*F*p)%Z) by (rewrite HF;reflexivity). lia. }
 assert (M5:(125000*p<=p*p)%Z).
 { pose proof (Z.mul_le_mono_nonneg_r _ _ p P0 PB). lia. }
 replace (ut*(2*p+5))%Z with (2*(ut*p)+5*ut)%Z by ring.
 replace ((d+1)*(8*p+19))%Z with (8*(d*p)+19*d+8*p+19)%Z by ring.
 clear H1 H2 PZ.
 revert M1 M2 M3 M4 M5 HF QC U0 P0 Z0. generalize (p*p)%Z,(zz*p)%Z,(ut*p)%Z,(d*p)%Z,(F*p)%Z. clear. intros. lia.
Qed.
Local Open Scope nat_scope.
Lemma lp_pow j : 3*lin3k_phi.Lp j+1=4^(S j).
Proof.
 induction j as [|j IH];[reflexivity|]. change (lin3k_phi.Lp (S j)) with (4*lin3k_phi.Lp j+1).
 rewrite (Nat.pow_succ_r' 4 (S j)). lia.
Qed.
Definition resOf n : nat :=
 lin3i25_sizes.farE (lin3e226_space.exitSize (S n)) (Pnx (lin3e223_place.upperP (level (S n)))) (level (S n)-4)+3.
Lemma res_band n : lin3i25_band.irrBand (S n) (resOf n).
Proof. unfold lin3i25_band.irrBand,resOf. apply le_n. Qed.
Local Transparent lin3e223_place.upperP.
Lemma base_floor n z hh :
 let k:=level n in let q:=lastTurn k in let T:=dP (lin3e584_row.profile k (S z)) in
 k=z+7 -> 2*hh<=8*q+42 ->
 2*T+32*4^(5+z)+4*P0K k+12<=lin3v19_hbot.baseH n hh.
Proof.
 intros k q T K Hh.
 pose proof (lin3v06_coarse.level_system n z K) as LS. cbv zeta in LS. fold k q in LS.
 destruct LS as (HF & FL & RH & _ & TH & TL & CN & _).
 destruct (lin3v05_band.top_facts k z K) as (_ & _ & _ & HT3 & _). cbv zeta in HT3. fold T in HT3.
 destruct (lin3v06_coarse.coarse_turn n z K) as (_ & Cq & _). fold k q in Cq.
 unfold lin3v19_hbot.baseH. cbv zeta. fold k q.
 set (ut:=lin3e705_end.turnsLeft (S n) hh).
 assert (CU:cntA (S n) false<=2*ut+8*q+45).
 { unfold ut,lin3e705_end.turnsLeft.
   assert (L2:lin3e705_end.leftCount (S n)<=2) by (unfold lin3e705_end.leftCount;destruct (Nat.even _);lia).
   pose proof (Nat.div_mod_eq (cntA (S n) false-2*hh-lin3e705_end.leftCount (S n)) 2) as DM.
   pose proof (Nat.mod_upper_bound (cntA (S n) false-2*hh-lin3e705_end.leftCount (S n)) 2 ltac:(lia)) as MU.
   lia. }
 pose proof (floor_arith (Z.of_nat (P0K k)) (Z.of_nat (4^(5+z))) (Z.of_nat (lin3e671_law.rootDate k)) (Z.of_nat q)
   (Z.of_nat (cntA (S n) false)) (Z.of_nat z) (Z.of_nat ut) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
   HF FL RH TH TL CN ltac:(lia)) as FA.
 assert (EK:PK k=2*P0K k+2) by (unfold PK;lia).
 assert (EP:lin3e223_place.upperP k=8*P0K k+16) by (unfold lin3e223_place.upperP,Pnx,PK;lia).
 rewrite EK,EP.
 revert FA HT3 Cq. generalize (lin3e671_law.rootDate k),(4^(5+z)),(P0K k). clearbody ut q T. clear.
 intros C F p FA HT3 Cq.
 assert (exists d,q=C+d) as (d & ->) by (exists (q-C);lia).
 replace (S (C+d-C)) with (d+1) by lia.
 lia.
Qed.
Theorem child_floor n z hh rc cb t u r kd hd y :
 let k:=level n in let q:=lastTurn k in
 let T1:=dP (lin3e584_row.profile (S k) (S (S z))) in
 k=z+7 -> Nat.even (S n)=false -> 2*hh<=8*q+42 ->
 lin3v17_cstep.WkI n z t u -> lin3v19_hchild.endSizeH n hh rc cb t u r z kd hd y ->
 3*lin3e112_cls.qE (S n)+24<=y /\ resOf n+21<=y /\ 4*T1+4*S z+78<=4*(y-1)+2*P0K (S k).
Proof.
 intros k q T1 K Ev Hh WI (kind & N & TS & _ & Lo & _).
 assert (E0:k-7-z=0) by lia.
 destruct TS as (s & p & rho & Rh & _ & Fr & _ & EN).
 fold k in Fr,EN,Lo. rewrite E0 in Fr,EN,Lo. rewrite Nat.add_0_r in EN,Lo.
 set (T:=dP (lin3e584_row.profile k (S z))) in *.
 destruct Fr as [Es Ep]. subst s p.
 assert (Ulo:lin3e687_row.dbAt k z+19<=u).
 { destruct WI as [Af|(_ & u' & -> & Af)];destruct Af as (L & _);unfold lin3e690_price.lowAt in L;fold k in L;
    [destruct t|];lia. }
 destruct (lin3v05_band.top_facts k z K) as (HF & HT1 & HT2 & HT3 & Hz & FL & P1 & _ & _ & E2).
 cbv zeta in HF,HT1,HT2,HT3,E2. fold T in HT1,HT2,HT3,E2.
 pose proof (lin3v05_band.alt_closed k z) as HA. fold T in HA.
 pose proof (lin3v05_band.db_closed k z) as HD. fold T in HD.
 assert (U2:2<=u) by lia.
 pose proof (lin3v05_end.tail_any t u r rho (lin3e584_plan.altitude k (S z)) (S (Pnx T)) U2 Rh) as ((NL & _) & _).
 cbv zeta in NL. rewrite <-EN in NL.
 pose proof (base_floor n z hh K Hh) as BF. cbv zeta in BF. fold k T in BF.
 unfold lin3v19_hchild.low10H in Lo. cbv zeta in Lo. fold k in Lo.
 assert (Lo2:lin3v19_hbot.baseH n hh+(3*T+9)+Pnx T+N+6<=y).
 { match type of Lo with context[Nat.max ?a ?b] =>
     pose proof (Nat.le_max_r a b) as MX;
     assert (BX:lin3v19_hbot.baseH n hh<=b) by (rewrite <-!Nat.add_assoc;apply Nat.le_add_r);
     revert Lo MX BX;generalize (Nat.max a b),b end.
   intros mx bb Lo MX BX. lia. }
 clear Lo.
 assert (LS:level (S n)=S k) by (unfold k,level;lia).
 pose proof (proj1 (lin3i25_sizes.level_far (S n) (level (S n)-4))) as HFar. cbv zeta in HFar.
 pose proof (lin3i25_sizes.rowP_closed (Pnx (lin3e223_place.upperP (level (S n)))) (level (S n)-4)) as HR.
 pose proof (lin3v17_lsize.top_is_row (S k) (S z) ltac:(lia)) as HT.
 pose proof (lin3i25_sizes.exit_gap (S n)) as HE.
 rewrite LS in HFar,HR,HE. fold T1 in HT. rewrite <-HT in HR.
 assert (ET1:T1=16*T+40+32*4^(5+z)) by exact E2.
 pose proof (lin3e112_cls.qE_pk (S n) Ev) as QE. pose proof (lp_pow (S (S (S n)))) as LP.
 replace (S (S (S (S n)))) with (2+(5+z)) in LP by (unfold k,level in K;lia).
 rewrite Nat.pow_add_r in LP. change (4^2) with 16 in LP.
 unfold resOf. rewrite LS. replace (S k-4) with (z+4) in * by lia.
 rewrite <-HR in HFar. clear HR.
 unfold Pnx in Lo2,NL.
 revert Lo2 NL BF HFar HE ET1 QE LP Ulo HA HD HF HT1 P1 Hz.
 generalize (lin3i25_sizes.farE (lin3e226_space.exitSize (S n)) (Pnx (lin3e223_place.upperP (S k))) (z+4)).
 generalize (lin3e226_space.exitSize (S n)),
  (Pnx (lin3e223_place.upperP (S k))),(P0K (S k)),(lin3e112_cls.qE (S n)),(lin3k_phi.Lp (S (S (S n)))),
  (lin3e687_row.dbAt k z),(lin3e584_plan.altitude k (S z)),(lin3v19_hbot.baseH n hh),(4^(5+z)),(P0K k).
 clearbody T T1. clear. intros. lia.
Qed.
Theorem child_floor_step n z hh rc cb :
 let k:=level n in let q:=lastTurn k in
 k=z+7 -> Nat.even (S n)=false -> 2*hh<=8*q+42 ->
 lin3i25_band.irrBand (S n) (resOf n) /\
 forall t u r kd hd y len,lin3v17_cstep.WkI n z t u ->
  lin3v19_hchild.endSizeH n hh rc cb t u r z kd hd y /\ lin3f81_top.lenAt n z y len ->
  3*lin3e112_cls.qE (S n)+24<=y /\ resOf n+21<=y.
Proof.
 intros k q K Ev Hh. split;[exact (res_band n)|].
 intros t u r kd hd y len WI (ES & _).
 destruct (child_floor n z hh rc cb t u r kd hd y K Ev Hh WI ES) as (A & B & _). exact (conj A B).
Qed.
