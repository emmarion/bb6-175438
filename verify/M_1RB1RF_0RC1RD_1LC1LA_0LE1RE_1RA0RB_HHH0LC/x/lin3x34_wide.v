From L3 Require lin3e15_ucls lin3e20_zone lin3e267_class lin3e267_law lin3e270_range lin3e27_geo lin3e302_pure lin3e305_room lin3e38_lvk lin3e38_lvl lin3e39_inst lin3e39_ncfz lin3e41_tow lin3e42_fast lin3e581_range lin3e9_inv lin3h32_line lin3h41_class lin3h41_four lin3h41_ok lin3h51_adm lin3h54_rect lin3x34_cap.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e27_geo.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e9_inv lin3e41_tow lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e42_fast.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3h51_adm lin3h54_rect.
Local Open Scope nat_scope.
Local Notation massG := lin3h32_line.massG.
Local Notation okG := lin3h32_line.okG.
Local Notation descriptor := lin3e267_class.descriptor.
Local Notation span := lin3e270_range.span.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation factor := lin3e302_pure.factor.
Local Notation childH := lin3e581_range.childH.
Local Notation ucb3 := lin3e39_ncfz.ucb3.
Local Notation residue := lin3e267_law.residue.
Local Notation RloG := lin3e15_ucls.RloG.
Local Notation vL := lin3e27_geo.vL.
From L3 Require Import lin3h41_class lin3h41_four lin3h41_ok lin3h51_adm lin3h54_rect lin3e15_ucls.
Local Open Scope Z_scope.
Theorem tower_value ka i cl h kc jc kk a b w V V0 v v0 B B1 :
 let e:=descriptor ka i cl h kc jc kk in let e1:=towerD ka (S i) a b w in
 let P:=dP e in let l:=dlam e in
 (6<=ka)%nat -> (2<=i<=199)%nat -> 1<=B1 ->
 (mZ (span ka (S i)) | 15*(factor P l*V)) ->
 0<=V0<=V -> 1024*B*V<=(l-1)*(4^Z.of_nat (lin3e38_lvl.PL ka (S i)))^4 -> 8192*l^8*B1<=B ->
 vL (dlam e1) (dkap e1) v=factor P l*V -> vL (dlam e1) (dkap e1) v0=factor P l*V0 -> 4^Z.of_nat P<=v0 ->
 okG e1 v /\ 1024*B1*vL (dlam e1) (dkap e1) v<=(dlam e1-1)*(4^Z.of_nat P)^4.
Proof.
 intros e e1 P l K I B1p DW V0p Sm HB M M0 Lo0.
 assert (K3:(3<=ka)%nat) by lia.
 destruct (lin3x34_cap.widths_wide ka (S i) K ltac:(lia)) as (W1 & W2). unfold childH in W1,W2.
 pose proof (lin3e267_class.next_descriptor ka i cl h kc jc kk ucb3 (span ka (S i)) a b w K3 ltac:(lia))
   as (EP & EL & EK & ER). fold e in EP,EL,EK,ER. change (descriptor ka (S i) ucb3 (span ka (S i)) a b w) with e1 in EP,EL,EK,ER.
 pose proof (regA_PL ka (S (S i)) K3) as R. change (lin3e38_lvl.PL ka (S (S i))) with P in R.
 assert (L2:2<=l) by (change (2<=lamT (S i));pose proof (lam_low (S i));lia).
 pose proof (small_T l (lin3e38_lvl.PL ka (S i)) V B B1 L2 B1p ltac:(lia) Sm HB) as T.
 change (Pnx (lin3e38_lvl.PL ka (S i))) with P in T.
 apply (next_ok e e1 V V0 v v0 B1 (lin3x34_cap.tower_wide ka (S i) a b w K ltac:(lia)) eq_refl eq_refl EP EL EK eq_refl).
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
Theorem tower_valueP ka i cl h kc jc kk a b w V V0 v v0 B1 :
 let e:=descriptor ka i cl h kc jc kk in let e1:=towerD ka (S i) a b w in
 let P:=dP e in let l:=dlam e in
 (6<=ka)%nat -> (2<=i<=199)%nat -> 1<=B1 ->
 (mZ (span ka (S i)) | 15*(factor P l*V)) ->
 0<=V0<=V -> 2^39*(l^7*V)*B1<=4^Z.of_nat P ->
 vL (dlam e1) (dkap e1) v=factor P l*V -> vL (dlam e1) (dkap e1) v0=factor P l*V0 -> 4^Z.of_nat P<=v0 ->
 okG e1 v /\ 1024*B1*vL (dlam e1) (dkap e1) v<=(dlam e1-1)*(4^Z.of_nat P)^4.
Proof.
 intros e e1 P l K I B1p DW V0p T M M0 Lo0.
 assert (K3:(3<=ka)%nat) by lia.
 destruct (lin3x34_cap.widths_wide ka (S i) K ltac:(lia)) as (W1 & W2). unfold childH in W1,W2.
 pose proof (lin3e267_class.next_descriptor ka i cl h kc jc kk ucb3 (span ka (S i)) a b w K3 ltac:(lia))
   as (EP & EL & EK & ER). fold e in EP,EL,EK,ER. change (descriptor ka (S i) ucb3 (span ka (S i)) a b w) with e1 in EP,EL,EK,ER.
 pose proof (regA_PL ka (S (S i)) K3) as R. change (lin3e38_lvl.PL ka (S (S i))) with P in R.
 assert (L2:2<=l) by (change (2<=lamT (S i));pose proof (lin3h41_four.lam_low (S i));lia).
 apply (lin3h41_ok.next_ok e e1 V V0 v v0 B1 (lin3x34_cap.tower_wide ka (S i) a b w K ltac:(lia)) eq_refl eq_refl EP EL EK eq_refl).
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
 - change (v mod mZ (span ka (S i))=residue ka (span ka (S i)) (S i)).
   apply (lin3h41_class.upper_class ka (S i) ucb3 (span ka (S i)) a b w (span ka (S i)) (factor P l*V) 1 v K3 ltac:(lia) DW).
   unfold lin3h32_line.massG. rewrite Z.mul_1_l. exact M.
Qed.
