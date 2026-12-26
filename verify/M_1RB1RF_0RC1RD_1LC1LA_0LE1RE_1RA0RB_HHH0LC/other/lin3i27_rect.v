From L3 Require lin3e15_ucls lin3e267_class lin3e270_range lin3e288_reserve lin3e302_pure lin3e34_tr lin3e38_lvl lin3e41_tow lin3e525_tick lin3e570_ready lin3e570_row lin3e581_range lin3e93_sweep lin3e9_inv lin3h32_line lin3h42_rect lin3h50_bridge lin3h51_adm lin3h52_entry lin3h53_three lin3h63_point.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e93_sweep lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e288_reserve lin3e9_inv lin3e34_tr lin3e525_tick lin3e302_pure lin3e38_lvl lin3e15_ucls lin3h32_line.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
From L3 Require Import lin3e581_range lin3e267_class lin3e270_range lin3h42_rect lin3h51_adm lin3h63_point.
Local Open Scope Z_scope.
Local Notation descriptor := lin3e267_class.descriptor.
Local Notation span := lin3e270_range.span.
Local Notation rowRect := lin3h42_rect.rowRect.
Local Notation cfL := lin3h32_line.cfL.
Local Notation readyGap := lin3e525_tick.readyGap.
Local Notation rich := lin3e288_reserve.rich.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation rowList := lin3e570_row.rowList.
Local Notation PL := lin3e38_lvl.PL.
Theorem next_clock ka i cl h kc jc kk a b w W x U K U1 K1 B :
 let e:=descriptor ka i cl h kc jc kk in let e1:=towerD ka (S i) a b w in
 let P:=dP e in let l:=dlam e in
 let W1:=factor P l*(cfL l 4 1*W) in
 (6<=ka)%nat -> (2<=i<=99)%nat -> rowRect e W x U K ->
 1024*B*(cfL l 4 1*W)<=(l-1)*(4^Z.of_nat (PL ka (S i)))^4 ->
 (K1<=U1)%nat -> (4<=U1)%nat -> (1<=K1)%nat -> 8192*l^8*(1*cfL (dlam e1) U1 K1)<=B ->
 (mZ (span ka (S i)) | 15*W) -> (mZ (childH ka (S i)) | 15*W) ->
 (16+4*U1<=U)%nat -> (6+2*U1<=K)%nat ->
 rowRect e1 W1 (childClock e (x 0%nat)) U1 K1 /\
 (forall B1, 1<=B1 -> 8192*l^8*(B1*cfL (dlam e1) 4 1)<=B ->
    1024*B1*(cfL (dlam e1) 4 1*W1)<=(dlam e1-1)*(4^Z.of_nat (PL ka (S (S i))))^4).
Proof.
 intros e e1 P l W1 K6 I R Sm HK1 HU4 HK0 Cor D1 D2 HU HK.
 set (G:=Z.to_N (Z.max (4096*(p4 P*p4 P)) (B0of P (dM e)))).
 pose proof (lin3h50_bridge.list_length e x 5) as Len. change (5/2)%nat with 2%nat in Len.
 pose proof (next_point ka i cl h kc jc kk a b w W x U K 4 (rowList e (x 0%nat) 5) G U1 K1 B) as T.
 cbv zeta in T. fold e e1 P l in T. rewrite Len in T. change (2-1)%nat with 1%nat in T. fold W1 in T.
 assert (Ri:rich P G) by (unfold rich,G;lia).
 assert (G0:readyGap e (rowList e (x 0%nat) 5,G,None,None)).
 { unfold readyGap,lin3e34_tr.GI. fold P. unfold G. lia. }
 destruct (T K6 I R Sm HK1 Cor D1 D2 (lin3h50_bridge.ladder_list e W x U K R 4) ltac:(lia) ltac:(lia) ltac:(lia) Ri G0)
   as (R1 & Pt).
 assert (R1':rowRect e1 W1 (childClock e (x 0%nat)) U1 K1).
 { apply (lin3h53_three.rect_ext _ _ _ _ _ _ R1). intros m Hm.
   exact (lin3h52_entry.xin_clock e W x U K R 0%nat m G ltac:(lia) ltac:(lia)). }
 split;[exact R1'|].
 intros B1 HB1 HB.
 pose proof (lin3h50_bridge.ladder_list e1 W1 _ U1 K1 R1' 4) as L1.
 pose proof (lin3h50_bridge.list_length e1 (childClock e (x 0%nat)) 5) as Len1. change (5/2)%nat with 2%nat in Len1.
 destruct (rowList e1 (childClock e (x 0%nat) 0%nat) 5) as [|v0 [|v1 rest]];[discriminate Len1|discriminate Len1|].
 destruct L1 as (_ & M1 & _).
 pose proof (Pt 4%nat 1%nat v1 B1 ltac:(lia) HU4 HK0 HB1 HB M1) as Q.
 unfold lin3h32_line.massG in M1. rewrite M1 in Q. exact Q.
Qed.
Lemma mZ_div a b : (a<=b)%nat -> (mZ a | mZ b).
Proof.
 intro H. unfold mZ. exists (4^Z.of_nat (b-a)). rewrite <-Z.pow_add_r by lia. f_equal. lia.
Qed.
Section Chain.
Variables (ka i0:nat) (cl:lin3e15_ucls.ucl) (h0 kc0 jc0 kk0:nat) (fa fb fw:nat->nat).
Variables (W0:Z) (x0:nat->Z) (Uf Kf:nat->nat) (Bf:nat->Z).
Definition rowT (j:nat) : lin3e41_tow.ldat :=
 match j with 0%nat => descriptor ka i0 cl h0 kc0 jc0 kk0 | S j' => towerD ka (S (i0+j')) (fa j') (fb j') (fw j') end.
Fixpoint WT (j:nat) : Z :=
 match j with 0%nat => W0
 | S j' => factor (dP (rowT j')) (dlam (rowT j'))*(cfL (dlam (rowT j')) 4 1*WT j') end.
Fixpoint XT (j:nat) : nat->Z :=
 match j with 0%nat => x0 | S j' => childClock (rowT j') (XT j' 0%nat) end.
Lemma row_shape j : exists c h a b w, rowT j=descriptor ka (i0+j) c h a b w.
Proof.
 destruct j as [|j].
 - rewrite Nat.add_0_r. exists cl,h0,kc0,jc0,kk0. reflexivity.
 - rewrite Nat.add_succ_r. unfold rowT,towerD. do 5 eexists. reflexivity.
Qed.
Lemma WT_div j : (W0 | WT j).
Proof.
 induction j as [|j IH];[exists 1;cbn [WT];lia|]. cbn [WT].
 apply Z.divide_mul_r. apply Z.divide_mul_r. exact IH.
Qed.
Definition rectInv (j:nat) : Prop :=
 rowRect (rowT j) (WT j) (XT j) (Uf j) (Kf j) /\
 1024*Bf j*(cfL (dlam (rowT j)) 4 1*WT j)<=(dlam (rowT j)-1)*(4^Z.of_nat (PL ka (S (i0+j))))^4.
Definition stepOK (j:nat) : Prop :=
 (Kf (S j)<=Uf (S j))%nat /\ (4<=Uf (S j))%nat /\ (1<=Kf (S j))%nat /\
 (16+4*Uf (S j)<=Uf j)%nat /\ (6+2*Uf (S j)<=Kf j)%nat /\ 1<=Bf (S j) /\
 8192*dlam (rowT j)^8*(1*cfL (dlam (rowT (S j))) (Uf (S j)) (Kf (S j)))<=Bf j /\
 8192*dlam (rowT j)^8*(Bf (S j)*cfL (dlam (rowT (S j))) 4 1)<=Bf j.
Theorem tower_chain J :
 (6<=ka)%nat -> (2<=i0)%nat -> (i0+J<=100)%nat -> rectInv 0 ->
 (forall j, (j<J)%nat -> stepOK j) -> (mZ (childH ka (i0+J)) | 15*W0) ->
 forall j, (j<=J)%nat -> rectInv j.
Proof.
 intros K6 I0 IJ B0 St Dv. induction j as [|j IH];intro Hj;[exact B0|].
 destruct (IH ltac:(lia)) as (R & Sm).
 destruct (St j ltac:(lia)) as (HK1 & HU4 & HK0 & HU & HK & HB1 & Cor & Hand).
 destruct (row_shape j) as (c & h & a & b & w & E).
 assert (DW:(15*W0 | 15*WT j)) by (apply Z.mul_divide_mono_l;exact (WT_div j)).
 assert (D2:(mZ (childH ka (S (i0+j))) | 15*WT j)).
 { apply (Z.divide_trans _ (15*W0));[|exact DW]. apply (Z.divide_trans _ (mZ (childH ka (i0+J))));[|exact Dv].
   apply mZ_div. unfold childH,lin3e270_range.span. lia. }
 assert (D1:(mZ (span ka (S (i0+j))) | 15*WT j)).
 { apply (Z.divide_trans _ (mZ (childH ka (S (i0+j)))));[|exact D2]. apply mZ_div. unfold childH. lia. }
 pose proof (next_clock ka (i0+j) c h a b w (fa j) (fb j) (fw j) (WT j) (XT j) (Uf j) (Kf j) (Uf (S j)) (Kf (S j)) (Bf j)) as T.
 cbv zeta in T. rewrite <-E in T.
 change (towerD ka (S (i0+j)) (fa j) (fb j) (fw j)) with (rowT (S j)) in T.
 destruct (T K6 ltac:(lia) R Sm HK1 HU4 HK0 Cor D1 D2 HU HK) as (R1 & Nx).
 unfold rectInv. rewrite Nat.add_succ_r. split;[exact R1|exact (Nx (Bf (S j)) HB1 Hand)].
Qed.
End Chain.
