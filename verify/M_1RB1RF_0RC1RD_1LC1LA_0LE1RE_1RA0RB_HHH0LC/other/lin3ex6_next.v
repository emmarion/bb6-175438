From L3 Require lin3e15_ucls lin3e20_zone lin3e267_class lin3e267_law lin3e270_complete lin3e270_range lin3e27_geo lin3e302_positive lin3e302_pure lin3e302_slope lin3e305_room lin3e35_kap lin3e38_lvk lin3e38_lvl lin3e39_inst lin3e39_ncfz lin3e40_x lin3e41_tow lin3e42_fast lin3e581_range lin3e93_sweep lin3ex6_wave lin3h22_values lin3h30_ladder lin3h32_line lin3h36_four lin3h41_four lin3h41_ok lin3h51_adm lin3h54_rect lin3i27_rect lin3x34_cap.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e93_sweep lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e42_fast lin3h30_ladder lin3e39_inst lin3e20_zone lin3e302_pure lin3e27_geo lin3h22_values.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation mass := (@massAt true).
Local Notation lad := (@ladder true).
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
From L3 Require Import lin3e302_slope lin3e302_pure lin3e38_lvl lin3e42_fast lin3e15_ucls lin3e39_ncfz lin3h32_line.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
From L3 Require Import lin3e581_range lin3e267_law.
From Coq Require Import Znumtheory.
From L3 Require Import lin3e40_x lin3e38_lvl lin3e39_inst lin3e267_class lin3e270_range lin3ex6_wave lin3h54_rect.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation towerD := lin3h51_adm.towerD.
Local Notation RloG := lin3e15_ucls.RloG.
Local Notation lamNext := lin3e27_geo.lamNext.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation okG := lin3h32_line.okG.
Local Notation massG := lin3h32_line.massG.
Local Notation cfL := lin3h32_line.cfL.
Local Notation descriptor := lin3e267_class.descriptor.
Local Notation residue := lin3e267_law.residue.
Local Notation sizeAt := lin3e270_range.sizeAt.
Local Notation factor := lin3e302_pure.factor.
Local Notation spread := lin3e302_slope.spread.
Lemma widths_wide ka i : (6<=ka)%nat -> (i<=200+ka)%nat -> (2*S (childH ka i)<=PbK ka)%nat /\ (childH ka i<=PL ka 2)%nat.
Proof. intros K I. exact (proj2 (widths_all ka i K I)). Qed.
Lemma tower_wide ka i a b w : (6<=ka)%nat -> (3<=i<=200+ka)%nat -> LvD (lin3h51_adm.towerD ka i a b w).
Proof.
 intros K I. destruct (widths_wide ka i K ltac:(lia)) as (W1 & W2). unfold childH in W1,W2.
 apply lin3e267_class.valid_descriptor;[lia|lia|lia|exact (lin3e40_x.clsX_D _ (or_introl eq_refl))|].
 exact (lin3e270_complete.higher_windows ka i ltac:(lia) ltac:(lia)).
Qed.
Theorem next_bound e e1 V V0 v v0 B :
 let P:=dP e in let l:=dlam e in let k:=dkap e in
 dP e1=Pnx P -> dlam e1=lamNext l -> dkap e1=lin3e39_inst.kapLv l k P ->
 dM e1=(4^Z.of_nat (dP e1)-(12*Z.of_nat (dP e1)+16))/4 -> dlo e1<=4^Z.of_nat P ->
 RegA P -> 2<=l -> 0<=dkap e1 -> 1<=B ->
 vL (dlam e1) (dkap e1) v=factor P l*V -> vL (dlam e1) (dkap e1) v0=factor P l*V0 -> 0<=V0<=V -> 4^Z.of_nat P<=v0 ->
 2^39*(l^7*V)*B<=4^Z.of_nat P ->
 dlo e1<=v<=dM e1 /\ 1024*B*vL (dlam e1) (dkap e1) v<=(dlam e1-1)*(4^Z.of_nat P)^4.
Proof.
 intros P l k EP El Ek EM Lo R L K0 B1 M M0 VV Lo0 T.
 pose proof (lin3e302_positive.factor_pos P l L) as FP.
 assert (O:v0<=v).
 { assert (X:factor P l*V0<=factor P l*V) by (apply Z.mul_le_mono_nonneg_l;lia).
   rewrite <-M,<-M0 in X. unfold vL in X. pose proof (lin3e27_geo.lamNext_ge l L) as LG. rewrite El in *.
   apply (Z.mul_le_mono_pos_l _ _ (lamNext l-1));lia. }
 rewrite El,Ek in M.
 destruct (lin3h41_ok.link_size P l k V v B L ltac:(rewrite <-Ek;exact K0) ltac:(lia) B1 M T) as (S1 & S2).
 split.
 - split;[lia|]. rewrite EM,EP.
   assert (YP:4^Z.of_nat (Pnx P)=65536*(4^Z.of_nat P)^4).
   { unfold Pnx. replace (Z.of_nat (4*P+8)) with (8+Z.of_nat P*4) by lia.
     rewrite Z.pow_add_r,Z.pow_mul_r by lia. reflexivity. }
   pose proof (lin3e305_room.wide_size (Pnx P) (proj2 (proj2 R))) as WS.
   assert (P4:0<=(4^Z.of_nat P)^4) by (apply Z.pow_nonneg;lia).
   apply Z.div_le_lower_bound;lia.
 - rewrite El,Ek,M. exact S2.
Qed.
Theorem tower_bound ka i cl h kc jc kk a b w V V0 v v0 B B1 :
 let e:=descriptor ka i cl h kc jc kk in let e1:=towerD ka (S i) a b w in
 let P:=dP e in let l:=dlam e in
 (6<=ka)%nat -> (2<=i<=199+ka)%nat -> 1<=B1 ->
 0<=V0<=V -> 1024*B*V<=(l-1)*(4^Z.of_nat (lin3e38_lvl.PL ka (S i)))^4 -> 8192*l^8*B1<=B ->
 vL (dlam e1) (dkap e1) v=factor P l*V -> vL (dlam e1) (dkap e1) v0=factor P l*V0 -> 4^Z.of_nat P<=v0 ->
 dlo e1<=v<=dM e1 /\ 1024*B1*vL (dlam e1) (dkap e1) v<=(dlam e1-1)*(4^Z.of_nat P)^4.
Proof.
 intros e e1 P l K I B1p V0p Sm HB M M0 Lo0.
 assert (K3:(3<=ka)%nat) by lia.
 destruct (widths_wide ka (S i) K ltac:(lia)) as (W1 & W2). unfold childH in W1,W2.
 pose proof (lin3e267_class.next_descriptor ka i cl h kc jc kk ucb3 (span ka (S i)) a b w K3 ltac:(lia))
   as (EP & EL & EK & ER). fold e in EP,EL,EK,ER. change (descriptor ka (S i) ucb3 (span ka (S i)) a b w) with e1 in EP,EL,EK,ER.
 pose proof (regA_PL ka (S (S i)) K3) as R. change (lin3e38_lvl.PL ka (S (S i))) with P in R.
 assert (L2:2<=l) by (change (2<=lamT (S i));pose proof (lam_low (S i));lia).
 pose proof (small_T l (lin3e38_lvl.PL ka (S i)) V B B1 L2 B1p ltac:(lia) Sm HB) as T.
 change (Pnx (lin3e38_lvl.PL ka (S i))) with P in T.
 apply (next_bound e e1 V V0 v v0 B1 EP EL EK eq_refl).
 - destruct R as ((Bd & _) & _). change (Z.of_N (RloG ucb3 (Pnx P))<=4^Z.of_nat P).
   pose proof (lin3e38_lvk.p4_lin P ltac:(lia)) as PL4. unfold RloG,Pnx. change (ub ucb3) with 3%N.
   clearbody P. clear - Bd PL4. lia.
 - exact R.
 - exact L2.
 - change (0<=kapT ka (S (S i))). exact (lin3e305_room.kap_all ka (S (S i)) K3).
 - exact B1p.
 - exact M.
 - exact M0.
 - exact V0p.
 - exact Lo0.
 - exact T.
Qed.
Theorem tower_boundP ka i cl h kc jc kk a b w V V0 v v0 B1 :
 let e:=descriptor ka i cl h kc jc kk in let e1:=towerD ka (S i) a b w in
 let P:=dP e in let l:=dlam e in
 (6<=ka)%nat -> (2<=i<=199+ka)%nat -> 1<=B1 ->
 0<=V0<=V -> 2^39*(l^7*V)*B1<=4^Z.of_nat P ->
 vL (dlam e1) (dkap e1) v=factor P l*V -> vL (dlam e1) (dkap e1) v0=factor P l*V0 -> 4^Z.of_nat P<=v0 ->
 dlo e1<=v<=dM e1 /\ 1024*B1*vL (dlam e1) (dkap e1) v<=(dlam e1-1)*(4^Z.of_nat P)^4.
Proof.
 intros e e1 P l K I B1p V0p T M M0 Lo0.
 assert (K3:(3<=ka)%nat) by lia.
 destruct (widths_wide ka (S i) K ltac:(lia)) as (W1 & W2). unfold childH in W1,W2.
 pose proof (lin3e267_class.next_descriptor ka i cl h kc jc kk ucb3 (span ka (S i)) a b w K3 ltac:(lia))
   as (EP & EL & EK & ER). fold e in EP,EL,EK,ER. change (descriptor ka (S i) ucb3 (span ka (S i)) a b w) with e1 in EP,EL,EK,ER.
 pose proof (regA_PL ka (S (S i)) K3) as R. change (lin3e38_lvl.PL ka (S (S i))) with P in R.
 assert (L2:2<=l) by (change (2<=lamT (S i));pose proof (lin3h41_four.lam_low (S i));lia).
 apply (next_bound e e1 V V0 v v0 B1 EP EL EK eq_refl).
 - destruct R as ((Bd & _) & _). change (Z.of_N (RloG ucb3 (Pnx P))<=4^Z.of_nat P).
   pose proof (lin3e38_lvk.p4_lin P ltac:(lia)) as PL4. unfold lin3e15_ucls.RloG,Pnx. change (lin3e15_ucls.ub ucb3) with 3%N.
   clearbody P. clear - Bd PL4. lia.
 - exact R.
 - exact L2.
 - change (0<=kapT ka (S (S i))). exact (lin3e305_room.kap_all ka (S (S i)) K3).
 - exact B1p.
 - exact M.
 - exact M0.
 - exact V0p.
 - exact Lo0.
 - exact T.
Qed.
Lemma carried_chain ka i0 cl h0 kc0 jc0 kk0 fa fb fw W0 : (6<=ka)%nat -> carried ka i0 W0 ->
 forall j, carried ka (i0+j) (lin3i27_rect.WT ka i0 cl h0 kc0 jc0 kk0 fa fb fw W0 j).
Proof.
 intros K B. induction j as [|j IH].
 - rewrite Nat.add_0_r. exact B.
 - rewrite Nat.add_succ_r. cbn [lin3i27_rect.WT].
   destruct (lin3i27_rect.row_shape ka i0 cl h0 kc0 jc0 kk0 fa fb fw j) as (c & h & a & b & w & E). rewrite E.
   exact (carried_up ka (i0+j) _ 4 1 K IH ltac:(lia) ltac:(lia)).
Qed.
Lemma carried_first ka w : (6<=ka)%nat -> carried ka 2 (factor (dP (lin3h36_four.e4 ka w)) (lamT 2)*(cfL (lamT 2) 4 1*lin3h36_four.W4 ka (lin3h30_ladder.coefAt 4 1))).
Proof. intro K. exact (carried_four ka _ 4 1 K (lin3x34_cap.deep_unit 4 1 ltac:(lia) ltac:(lia)) ltac:(lia) ltac:(lia)). Qed.
