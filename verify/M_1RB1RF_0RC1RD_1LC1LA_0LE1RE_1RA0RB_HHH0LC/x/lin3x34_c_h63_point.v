From L3 Require lin3e15_ucls lin3e20_zone lin3e267_class lin3e270_range lin3e27_geo lin3e288_reserve lin3e302_positive lin3e302_pure lin3e305_room lin3e38_lvl lin3e39_inst lin3e39_ncfz lin3e41_tow lin3e42_fast lin3e525_tick lin3e581_range lin3e9_inv lin3h32_line lin3h41_four lin3h41_mass lin3h42_nine lin3h51_adm lin3h54_rect lin3x17_row lin3x34_c_h42_mass lin3x34_c_h42_nine lin3x34_c_h42_rect lin3x34_cap lin3x34_wide.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e288_reserve lin3e39_inst lin3e20_zone lin3e9_inv lin3e27_geo lin3e525_tick lin3e302_pure lin3e38_lvl lin3e42_fast lin3e15_ucls lin3e39_ncfz lin3h32_line.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
From L3 Require Import lin3e581_range lin3e267_class lin3e270_range lin3h41_mass lin3h41_four lin3h42_nine lin3h51_adm lin3h54_rect.
Local Open Scope Z_scope.
Local Notation descriptor := lin3e267_class.descriptor.
Local Notation span := lin3e270_range.span.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation ladderG := lin3h32_line.ladderG.
Local Notation massG := lin3h32_line.massG.
Local Notation cfL := lin3h32_line.cfL.
Local Notation okG := lin3h32_line.okG.
Local Notation readyGap := lin3e525_tick.readyGap.
Local Notation rich := lin3e288_reserve.rich.
Theorem next_point ka i cl h kc jc kk a b w W x U K u rs G U1 K1 B :
 let e:=descriptor ka i cl h kc jc kk in let e1:=towerD ka (S i) a b w in
 let P:=dP e in let l:=dlam e in
 let W1:=factor P l*(cfL l u (length rs-1)*W) in
 (6<=ka)%nat -> (2<=i<=199)%nat -> rowRect e W x U K ->
 1024*B*(cfL l u (length rs-1)*W)<=(l-1)*(4^Z.of_nat (lin3e38_lvl.PL ka (S i)))^4 ->
 (K1<=U1)%nat -> 8192*l^8*(1*cfL (dlam e1) U1 K1)<=B ->
 (mZ (span ka (S i)) | 15*W) -> (mZ (childH ka (S i)) | 15*W) ->
 ladderG e W u 0 rs -> (1<=length rs /\ 3*length rs<=2*u+3)%nat -> (u+4*U1+8<=U)%nat -> (length rs+2*U1+4<=K)%nat -> rich P G ->
 readyGap e (rs,G,None,None) ->
 rowRect e1 W1 (xinR e x u rs G) U1 K1 /\
 (forall u1 k1 v B1, (k1<=u1)%nat -> (u1<=U1)%nat -> (k1<=K1)%nat -> 1<=B1 ->
    8192*l^8*(B1*cfL (dlam e1) u1 k1)<=B -> massG e1 W1 (cfL (dlam e1) u1 k1) v ->
    1024*B1*vL (dlam e1) (dkap e1) v<=(dlam e1-1)*(4^Z.of_nat P)^4).
Proof.
 intros e e1 P l W1 Hka I RG S1 HK1 HB DW DWc L Hn HU HK Ri G0.
 assert (K3:(3<=ka)%nat) by lia.
 pose proof RG as (HD & HA & H4 & Hl & HW & Hin & Htest & _).
 destruct (lin3x34_cap.widths_wide ka (S i) Hka ltac:(lia)) as (Wa & Wb). unfold childH in Wa,Wb.
 pose proof (lin3e267_class.next_descriptor ka i cl h kc jc kk ucb3 (span ka (S i)) a b w K3 ltac:(lia))
   as (EP & EL & EK & ER). fold e in EP,EL,EK,ER. change (descriptor ka (S i) ucb3 (span ka (S i)) a b w) with e1 in EP,EL,EK,ER.
 set (x1:=xinR e x u rs G) in *.
 assert (Hin1:forall m, (m<=U1)%nat -> massG e1 W1 (dlam e1^Z.of_nat m) (x1 m)).
 { intros m Hm. exact (lin3x34_c_h42_mass.input_lawQ e W x U K RG e1 u rs G m EL EK L Hn ltac:(lia) ltac:(lia) Ri G0). }
 assert (Lo0:4^Z.of_nat P<=x1 0%nat).
 { assert (Y2:0<=dkap e) by exact (lin3e305_room.kap_all ka (S i) K3).
   assert (Lo1:1<=dlo e) by (change (1<=Z.of_N (RloG cl (lin3e38_lvl.PL ka (S (S i)))));unfold RloG;lia).
   exact (lin3x34_c_h42_nine.born_floor e W x U K u rs G RG Y2 Lo1 L Hn ltac:(lia) ltac:(lia) Ri G0). }
 set (V0:=cfL l u (length rs-1)*W) in *.
 assert (V00:0<=V0).
 { apply Z.mul_nonneg_nonneg;[|exact HW]. pose proof (cf_pos l u (length rs-1) Hl). lia. }
 assert (M0:vL (dlam e1) (dkap e1) (x1 0%nat)=factor P l*V0).
 { pose proof (Hin1 0%nat ltac:(lia)) as M0. unfold massG in M0.
   change (Z.of_nat 0) with 0 in M0. rewrite Z.pow_0_r,Z.mul_1_l in M0. exact M0. }
 assert (L1:4<=dlam e1) by (change (4<=lamT (S (S i)));pose proof (lam_low (S (S i)));lia).
 assert (L2:2<=l) by lia.
 assert (W10:0<=W1).
 { unfold W1. apply Z.mul_nonneg_nonneg;[|exact V00].
   pose proof (lin3e302_positive.factor_pos P l ltac:(lia)). lia. }
 assert (OK:forall u1 k1 v B1, (k1<=u1)%nat -> 1<=B1 -> 8192*l^8*(B1*cfL (dlam e1) u1 k1)<=B ->
   massG e1 W1 (cfL (dlam e1) u1 k1) v ->
   okG e1 v /\ 1024*B1*vL (dlam e1) (dkap e1) v<=(dlam e1-1)*(4^Z.of_nat P)^4).
 { intros u1 k1 v B1 Hk B1p HB1 M.
   pose proof (cf_pos (dlam e1) u1 k1 L1) as C5.
   set (c5:=cfL (dlam e1) u1 k1) in *.
   apply (lin3x34_wide.tower_value ka i cl h kc jc kk a b w (c5*V0) V0 v (x1 0%nat) (8192*l^8*B1) B1 Hka I B1p).
   - unfold V0. replace (factor (dP (descriptor ka i cl h kc jc kk)) (dlam (descriptor ka i cl h kc jc kk))*(c5*(cfL l u (length rs-1)*W)))
       with (factor P l*c5*(cfL l u (length rs-1)*W)) by (unfold P,l,e;ring).
     replace (15*(factor P l*c5*(cfL l u (length rs-1)*W))) with (15*((factor P l*c5)*(cfL l u (length rs-1)*W))) by ring.
     exact (div_up _ _ _ _ DW).
   - split;[exact V00|]. clear - C5 V00. nia.
   - fold e l. apply (Z.le_trans _ (1024*B*V0));[|exact S1].
     revert HB1. replace (8192*l^8*(B1*c5)) with (8192*l^8*B1*c5) by ring. generalize (8192*l^8*B1).
     clear - V00. intros t HB.
     assert (A2:t*c5*V0<=B*V0) by (apply Z.mul_le_mono_nonneg_r;lia).
     lia.
   - apply Z.le_refl.
   - unfold massG in M. change (vL (dlam e1) (dkap e1) v=factor P l*(c5*V0)). rewrite M. unfold W1. ring.
   - exact M0.
   - exact Lo0. }
 split;[|intros u1 k1 v B1 Hk Hu Hkk B1p HB1 M;exact (proj2 (OK u1 k1 v B1 Hk B1p HB1 M))].
 assert (OKr:forall u1 k1 v, (k1<=u1)%nat -> (u1<=U1)%nat -> (k1<=K1)%nat -> massG e1 W1 (cfL (dlam e1) u1 k1) v -> okG e1 v).
 { intros u1 k1 v Hk Hu Hkk M.
   assert (Q:8192*l^8*(1*cfL (dlam e1) u1 k1)<=B).
   { apply (Z.le_trans _ (8192*l^8*(1*cfL (dlam e1) U1 K1)));[|exact HB].
     pose proof (cf_rect (dlam e1) u1 k1 U1 K1 L1 Hk Hu Hkk HK1) as C5t.
     assert (T0:0<=8192*l^8) by (apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]).
     apply Z.mul_le_mono_nonneg_l;[exact T0|]. lia. }
   exact (proj1 (OK u1 k1 v 1 Hk (Z.le_refl 1) Q M)). }
 assert (DW1:(mZ (childH ka (S i)) | 15*W1)) by (unfold W1;exact (div_up _ _ _ _ DWc)).
 apply (lin3x34_c_h42_rect.rect_of e1 W1 x1 0%nat U1 K1);[|exact Hin1|exact OKr].
 apply (lin3x34_cap.aligned_wide ka (S i) ucb3 (span ka (S i)) a b w W1 x1 0%nat Hka ltac:(lia)).
 - exact DW1.
 - exact (lin3x34_cap.tower_wide ka (S i) a b w Hka ltac:(lia)).
 - exact (regA_PL ka (S (S (S i))) K3).
 - change (4<=dP e1)%nat. rewrite EP. unfold Pnx. lia.
 - exact L1.
 - exact W10.
 - intros u0 Hu0. apply Hin1. lia.
 - intros u1 k1 v Hk Hu M. exact (OKr u1 k1 v Hk ltac:(lia) ltac:(lia) M).
Qed.
