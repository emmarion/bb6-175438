From L3 Require lin3e15_ucls lin3e267_class lin3e270_range lin3e288_reserve lin3e302_pure lin3e34_tr lin3e38_lvl lin3e39_ncfz lin3e41_tow lin3e525_tick lin3e570_ready lin3e570_row lin3e581_range lin3e93_sweep lin3ex6_next lin3ex6_wave lin3ex6u_c_h50_bridge lin3ex6u_c_h52_entry lin3ex6u_c_h53_three lin3ex6u_c_h63_point lin3ex6u_c_i27_rect lin3h17_e546_gate lin3h22_values lin3h30_ladder lin3h32_line lin3h51_adm lin3i27_rect lin3i35_chain lin3x17_row.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e93_sweep lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e288_reserve lin3h30_ladder lin3e34_tr lin3e302_pure lin3h17_e546_gate lin3e525_tick lin3h22_values.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation mass := (@massAt true).
Local Notation lad := (@ladder true).
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
From L3 Require Import lin3e302_pure lin3e38_lvl lin3e15_ucls lin3e39_ncfz lin3h32_line.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
From L3 Require Import lin3e581_range lin3e267_class lin3e270_range lin3h51_adm.
Local Open Scope Z_scope.
Local Notation RL := (@lin3h17_e546_gate.rootLimit true).
From L3 Require Import lin3i27_rect.
Local Open Scope Z_scope.
Local Notation descriptor := lin3e267_class.descriptor.
Local Notation span := lin3e270_range.span.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation cfL := lin3h32_line.cfL.
Local Notation readyGap := lin3e525_tick.readyGap.
Local Notation rich := lin3e288_reserve.rich.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation rowList := lin3e570_row.rowList.
Local Notation PL := lin3e38_lvl.PL.
From L3 Require Import lin3i35_chain.
Lemma rect_clock e e1 W1 x1 r U1 K1 : lin3e41_tow.ChD e e1 -> rowRect e1 W1 x1 U1 K1 ->
 x1 0%nat=childClock e r 0%nat -> rowRect e1 W1 (childClock e r) U1 K1.
Proof.
 intros C R E. apply (lin3ex6u_c_h53_three.rect_ext _ _ _ _ _ _ R). intros m Hm.
 rewrite (lin3ex6u_c_h50_bridge.rect_input e1 W1 x1 U1 K1 R m Hm),E. exact (clock_link e e1 r m C).
Qed.
Theorem next_exact ka i cl h kc jc kk a b w W x U K U1 K1 B :
 let e:=descriptor ka i cl h kc jc kk in let e1:=towerD ka (S i) a b w in
 let P:=dP e in let l:=dlam e in
 let W1:=factor P l*(cfL l 4 1*W) in
 (6<=ka)%nat -> (2<=i<=199+ka)%nat -> rowRect e W x U K ->
 1024*B*(cfL l 4 1*W)<=(l-1)*(4^Z.of_nat (PL ka (S i)))^4 ->
 (K1<=U1)%nat -> (4<=U1)%nat -> (1<=K1)%nat -> 8192*l^8*(1*cfL (dlam e1) U1 K1)<=B ->
 lin3ex6_wave.carried ka (S i) W1 ->
 (12+4*U1<=U)%nat -> (6+2*U1<=K)%nat ->
 rowRect e1 W1 (childClock e (x 0%nat)) U1 K1 /\
 (forall B1, 1<=B1 -> 8192*l^8*(B1*cfL (dlam e1) 4 1)<=B ->
    1024*B1*(cfL (dlam e1) 4 1*W1)<=(dlam e1-1)*(4^Z.of_nat (PL ka (S (S i))))^4).
Proof.
 intros e e1 P l W1 K6 I R Sm HK1 HU4 HK0 Cor D1 HU HK.
 set (G:=Z.to_N (Z.max (4096*(p4 P*p4 P)) (B0of P (dM e)))).
 pose proof (lin3ex6u_c_h50_bridge.list_length e x 5) as Len. change (5/2)%nat with 2%nat in Len.
 pose proof (lin3ex6u_c_h63_point.next_point ka i cl h kc jc kk a b w W x U K 4 (rowList e (x 0%nat) 5) G U1 K1 B) as T.
 cbv zeta in T. fold e e1 P l in T. rewrite Len in T. change (2-1)%nat with 1%nat in T. fold W1 in T.
 assert (Ri:rich P G) by (unfold rich,G;lia).
 assert (G0:readyGap e (rowList e (x 0%nat) 5,G,None,None)).
 { unfold readyGap,lin3e34_tr.GI. fold P. unfold G. lia. }
 destruct (T K6 I R Sm HK1 Cor D1 (lin3ex6u_c_h50_bridge.ladder_list e W x U K R 4) ltac:(lia) ltac:(lia) ltac:(lia) Ri G0)
   as (R1 & Pt).
 assert (Ch:lin3e41_tow.ChD e e1).
 { destruct (lin3ex6_next.widths_wide ka (S i) K6 ltac:(lia)) as (Wa & _). unfold childH in Wa.
   exact (lin3e267_class.next_descriptor ka i cl h kc jc kk ucb3 (span ka (S i)) a b w ltac:(lia) ltac:(lia)). }
 assert (R1':rowRect e1 W1 (childClock e (x 0%nat)) U1 K1).
 { apply (rect_clock e e1 W1 _ (x 0%nat) U1 K1 Ch R1).
   exact (lin3ex6u_c_h52_entry.xin_clock e W x U K R 0%nat 0%nat G ltac:(lia) ltac:(lia)). }
 split;[exact R1'|].
 intros B1 HB1 HB.
 pose proof (lin3ex6u_c_h50_bridge.ladder_list e1 W1 _ U1 K1 R1' 4) as L1.
 pose proof (lin3ex6u_c_h50_bridge.list_length e1 (childClock e (x 0%nat)) 5) as Len1. change (5/2)%nat with 2%nat in Len1.
 destruct (rowList e1 (childClock e (x 0%nat) 0%nat) 5) as [|v0 [|v1 rest]];[discriminate Len1|discriminate Len1|].
 destruct L1 as (_ & M1 & _).
 pose proof (Pt 4%nat 1%nat v1 B1 ltac:(lia) HU4 HK0 HB1 HB M1) as Q.
 unfold lin3h32_line.massG in M1. rewrite M1 in Q. exact Q.
Qed.
Section ChainX.
Variables (ka i0:nat) (cl:lin3e15_ucls.ucl) (h0 kc0 jc0 kk0:nat) (fa fb fw:nat->nat).
Variables (W0:Z) (x0:nat->Z) (Uf Kf:nat->nat) (Bf:nat->Z).
Local Notation rowX := (rowT ka i0 cl h0 kc0 jc0 kk0 fa fb fw).
Local Notation WX := (WT ka i0 cl h0 kc0 jc0 kk0 fa fb fw W0).
Local Notation XX := (XT ka i0 cl h0 kc0 jc0 kk0 fa fb fw x0).
Local Notation invX := (lin3ex6u_c_i27_rect.rectInv ka i0 cl h0 kc0 jc0 kk0 fa fb fw W0 x0 Uf Kf Bf).
Definition stepX (j:nat) : Prop :=
 (Kf (S j)<=Uf (S j))%nat /\ (4<=Uf (S j))%nat /\ (1<=Kf (S j))%nat /\
 (12+4*Uf (S j)<=Uf j)%nat /\ (6+2*Uf (S j)<=Kf j)%nat /\ 1<=Bf (S j) /\
 8192*dlam (rowX j)^8*(1*cfL (dlam (rowX (S j))) (Uf (S j)) (Kf (S j)))<=Bf j /\
 8192*dlam (rowX j)^8*(Bf (S j)*cfL (dlam (rowX (S j))) 4 1)<=Bf j.
Theorem chain_exact J :
 (6<=ka)%nat -> (2<=i0)%nat -> (i0+J<=200+ka)%nat -> invX 0%nat ->
 (forall j, (j<J)%nat -> stepX j) -> lin3ex6_wave.carried ka i0 W0 ->
 forall j, (j<=J)%nat -> invX j.
Proof.
 intros K6 I0 IJ B0 St Dv. induction j as [|j IH];intro Hj;[exact B0|].
 destruct (IH ltac:(lia)) as (R & Sm).
 destruct (St j ltac:(lia)) as (HK1 & HU4 & HK0 & HU & HK & HB1 & Cor & Hand).
 destruct (row_shape ka i0 cl h0 kc0 jc0 kk0 fa fb fw j) as (c & h & a & b & w & E).
 pose proof (lin3ex6_next.carried_chain ka i0 cl h0 kc0 jc0 kk0 fa fb fw W0 K6 Dv (S j)) as D1. rewrite Nat.add_succ_r in D1. cbn [lin3i27_rect.WT] in D1.
 pose proof (next_exact ka (i0+j) c h a b w (fa j) (fb j) (fw j) (WX j) (XX j) (Uf j) (Kf j) (Uf (S j)) (Kf (S j)) (Bf j)) as T.
 cbv zeta in T. rewrite <-E in T.
 change (towerD ka (S (i0+j)) (fa j) (fb j) (fw j)) with (rowX (S j)) in T.
 destruct (T K6 ltac:(lia) R Sm HK1 HU4 HK0 Cor D1 HU HK) as (R1 & Nx).
 unfold lin3ex6u_c_i27_rect.rectInv. rewrite Nat.add_succ_r. split;[exact R1|exact (Nx (Bf (S j)) HB1 Hand)].
Qed.
End ChainX.
