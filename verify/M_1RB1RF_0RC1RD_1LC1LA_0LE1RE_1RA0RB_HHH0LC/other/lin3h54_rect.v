From L3 Require lin3e15_ucls lin3e20_zone lin3e267_class lin3e267_law lin3e270_range lin3e27_geo lin3e302_pure lin3e305_room lin3e38_lvk lin3e38_lvl lin3e39_inst lin3e39_ncfz lin3e41_tow lin3e42_fast lin3e581_range lin3e9_inv lin3h32_line lin3h41_class lin3h41_four lin3h41_ok lin3h51_adm.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e39_inst lin3e20_zone lin3e9_inv lin3e27_geo lin3e302_pure lin3e38_lvl lin3e42_fast lin3e15_ucls lin3e39_ncfz lin3h32_line.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
From L3 Require Import lin3e581_range lin3e267_class lin3e267_law lin3e270_range lin3h41_class lin3h41_ok lin3h41_four lin3h51_adm.
Local Open Scope Z_scope.
Local Notation descriptor := lin3e267_class.descriptor.
Local Notation span := lin3e270_range.span.
Lemma small_T l Pp V B B1 : 2<=l -> 1<=B1 -> 0<=V -> 1024*B*V<=(l-1)*(4^Z.of_nat Pp)^4 -> 8192*l^8*B1<=B ->
 2^39*(l^7*V)*B1<=4^Z.of_nat (Pnx Pp).
Proof.
 intros L B1p V0 Sm HB.
 assert (YP:4^Z.of_nat (Pnx Pp)=65536*(4^Z.of_nat Pp)^4).
 { unfold Pnx. replace (Z.of_nat (4*Pp+8)) with (8+Z.of_nat Pp*4) by lia.
   rewrite Z.pow_add_r,Z.pow_mul_r by lia. reflexivity. }
 rewrite YP. change (2^39) with 549755813888.
 assert (X0:0<=(4^Z.of_nat Pp)^4) by (apply Z.pow_nonneg;apply Z.pow_nonneg;lia).
 set (X:=(4^Z.of_nat Pp)^4) in *.
 assert (L7:0<=l^7) by (apply Z.pow_nonneg;lia).
 assert (E8:l^8=l*l^7) by (change 8 with (Z.succ 7);rewrite Z.pow_succ_r by lia;reflexivity).
 rewrite E8 in HB. set (Y:=l^7) in *. clearbody X Y. clear - X0 L7 HB Sm V0 B1p L.
 assert (A:8192*(l*Y)*B1*(1024*V)<=B*(1024*V)) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (A2:l*(8388608*(Y*V*B1))<=l*X) by lia.
 assert (A3:8388608*(Y*V*B1)<=X) by (apply (Z.mul_le_mono_pos_l _ _ l);lia).
 lia.
Qed.
Theorem tower_value ka i cl h kc jc kk a b w V V0 v v0 B B1 :
 let e:=descriptor ka i cl h kc jc kk in let e1:=towerD ka (S i) a b w in
 let P:=dP e in let l:=dlam e in
 (6<=ka)%nat -> (2<=i<=99)%nat -> 1<=B1 ->
 (mZ (span ka (S i)) | 15*(factor P l*V)) ->
 0<=V0<=V -> 1024*B*V<=(l-1)*(4^Z.of_nat (lin3e38_lvl.PL ka (S i)))^4 -> 8192*l^8*B1<=B ->
 vL (dlam e1) (dkap e1) v=factor P l*V -> vL (dlam e1) (dkap e1) v0=factor P l*V0 -> 4^Z.of_nat P<=v0 ->
 okG e1 v /\ 1024*B1*vL (dlam e1) (dkap e1) v<=(dlam e1-1)*(4^Z.of_nat P)^4.
Proof.
 intros e e1 P l K I B1p DW V0p Sm HB M M0 Lo0.
 assert (K3:(3<=ka)%nat) by lia.
 destruct (upper_widths ka (S i) K ltac:(lia)) as (W1 & W2). unfold childH in W1,W2.
 pose proof (lin3e267_class.next_descriptor ka i cl h kc jc kk ucb3 (span ka (S i)) a b w K3 ltac:(lia))
   as (EP & EL & EK & ER). fold e in EP,EL,EK,ER. change (descriptor ka (S i) ucb3 (span ka (S i)) a b w) with e1 in EP,EL,EK,ER.
 pose proof (regA_PL ka (S (S i)) K3) as R. change (lin3e38_lvl.PL ka (S (S i))) with P in R.
 assert (L2:2<=l) by (change (2<=lamT (S i));pose proof (lam_low (S i));lia).
 pose proof (small_T l (lin3e38_lvl.PL ka (S i)) V B B1 L2 B1p ltac:(lia) Sm HB) as T.
 change (Pnx (lin3e38_lvl.PL ka (S i))) with P in T.
 apply (next_ok e e1 V V0 v v0 B1 (tower_ok ka (S i) a b w K ltac:(lia)) eq_refl eq_refl EP EL EK eq_refl).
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
 - change (v mod mZ (span ka (S i))=residue ka (span ka (S i)) (S i)).
   apply (upper_class ka (S i) ucb3 (span ka (S i)) a b w (span ka (S i)) (factor P l*V) 1 v K3 ltac:(lia) DW).
   unfold massG. rewrite Z.mul_1_l. exact M.
Qed.
Lemma div_up m F c W : (m | 15*W) -> (m | 15*(F*(c*W))).
Proof. intros [q Q]. exists (F*c*q). replace (15*(F*(c*W))) with (F*c*(15*W)) by ring. rewrite Q. ring. Qed.
