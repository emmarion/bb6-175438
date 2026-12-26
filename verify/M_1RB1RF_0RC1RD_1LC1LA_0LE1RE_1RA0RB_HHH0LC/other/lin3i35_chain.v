From L3 Require lin3e15_ucls lin3e267_class lin3e270_range lin3e27_geo lin3e288_reserve lin3e302_pure lin3e34_tr lin3e38_lvl lin3e39_inst lin3e39_ncfz lin3e40_x lin3e41_tow lin3e525_tick lin3e566_weight lin3e570_ready lin3e570_row lin3e581_range lin3e93_sweep lin3e9_inv lin3h17_e546_gate lin3h22_values lin3h30_ladder lin3h32_band lin3h32_line lin3h36_four lin3h41_class lin3h41_four lin3h42_rect lin3h50_bridge lin3h51_adm lin3h52_entry lin3h53_three lin3h57_corner lin3h63_point lin3i27_rect lin3i31_base lin3i31_slack.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e93_sweep lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e288_reserve lin3h30_ladder lin3e39_inst lin3e9_inv lin3e34_tr lin3e27_geo lin3h17_e546_gate lin3e525_tick lin3h22_values lin3e302_pure lin3e38_lvl lin3e15_ucls lin3e39_ncfz lin3h32_band lin3h32_line.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
From L3 Require Import lin3e581_range lin3e267_class lin3e270_range lin3h41_class lin3h36_four lin3h41_four lin3h42_rect lin3h51_adm.
Local Open Scope Z_scope.
Local Notation RL := (@lin3h17_e546_gate.rootLimit true).
From L3 Require Import lin3h63_point lin3h57_corner lin3i27_rect lin3i31_slack lin3i31_base.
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
Lemma clock_link d f r u : lin3e41_tow.ChD d f ->
 lin3e570_row.rowIn f (childClock d r 0%nat) u=childClock d r u.
Proof.
 intros (_ & L & K & _). unfold lin3e570_row.rowIn,childClock,lin3e566_weight.childTerm. rewrite L,K. reflexivity.
Qed.
Lemma rect_clock e e1 W1 x1 r U1 K1 : lin3e41_tow.ChD e e1 -> rowRect e1 W1 x1 U1 K1 ->
 x1 0%nat=childClock e r 0%nat -> rowRect e1 W1 (childClock e r) U1 K1.
Proof.
 intros C R E. apply (lin3h53_three.rect_ext _ _ _ _ _ _ R). intros m Hm.
 rewrite (lin3h50_bridge.rect_input e1 W1 x1 U1 K1 R m Hm),E. exact (clock_link e e1 r m C).
Qed.
Theorem next_exact ka i cl h kc jc kk a b w W x U K U1 K1 B :
 let e:=descriptor ka i cl h kc jc kk in let e1:=towerD ka (S i) a b w in
 let P:=dP e in let l:=dlam e in
 let W1:=factor P l*(cfL l 4 1*W) in
 (6<=ka)%nat -> (2<=i<=99)%nat -> rowRect e W x U K ->
 1024*B*(cfL l 4 1*W)<=(l-1)*(4^Z.of_nat (PL ka (S i)))^4 ->
 (K1<=U1)%nat -> (4<=U1)%nat -> (1<=K1)%nat -> 8192*l^8*(1*cfL (dlam e1) U1 K1)<=B ->
 (mZ (span ka (S i)) | 15*W) -> (mZ (childH ka (S i)) | 15*W) ->
 (12+4*U1<=U)%nat -> (6+2*U1<=K)%nat ->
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
 assert (Ch:lin3e41_tow.ChD e e1).
 { destruct (lin3h41_class.upper_widths ka (S i) K6 ltac:(lia)) as (Wa & _). unfold childH in Wa.
   exact (lin3e267_class.next_descriptor ka i cl h kc jc kk ucb3 (span ka (S i)) a b w ltac:(lia) ltac:(lia)). }
 assert (R1':rowRect e1 W1 (childClock e (x 0%nat)) U1 K1).
 { apply (rect_clock e e1 W1 _ (x 0%nat) U1 K1 Ch R1).
   exact (lin3h52_entry.xin_clock e W x U K R 0%nat 0%nat G ltac:(lia) ltac:(lia)). }
 split;[exact R1'|].
 intros B1 HB1 HB.
 pose proof (lin3h50_bridge.ladder_list e1 W1 _ U1 K1 R1' 4) as L1.
 pose proof (lin3h50_bridge.list_length e1 (childClock e (x 0%nat)) 5) as Len1. change (5/2)%nat with 2%nat in Len1.
 destruct (rowList e1 (childClock e (x 0%nat) 0%nat) 5) as [|v0 [|v1 rest]];[discriminate Len1|discriminate Len1|].
 destruct L1 as (_ & M1 & _).
 pose proof (Pt 4%nat 1%nat v1 B1 ltac:(lia) HU4 HK0 HB1 HB M1) as Q.
 unfold lin3h32_line.massG in M1. rewrite M1 in Q. exact Q.
Qed.
Theorem four_exact ka w a b w' c0 x U3 K3 U' U5 K5 B :
 let e:=e4 ka w in let e5:=lin3e267_class.d5K ka a b w' in let P:=dP e in let W:=W4 ka c0 in
 let W5:=factor P (lamT 2)*(cfL (lamT 2) 4 1*W) in
 (9<=ka<=17)%nat -> RL ka (4*U'+24)%nat -> RL ka (4*(U'+9)+24)%nat ->
 rowRect e W x U3 K3 -> 0<=c0 -> (lam2^2 | c0) ->
 (12+4*U5<=U3)%nat -> (6+2*U5<=K3)%nat -> (K5<=U5)%nat -> (4<=U5)%nat -> (1<=K5)%nat -> 1<=B ->
 2^40*lamT 2^8*(1*(cfL (lamT 3) U5 K5*(cfL (lamT 2) 4 1*c0)))<=wt U' ->
 2^40*lamT 2^8*(B*(cfL (lamT 3) 4 1*(cfL (lamT 2) 4 1*c0)))<=wt U' ->
 rowRect e5 W5 (childClock e (x 0%nat)) U5 K5 /\
 1024*B*(cfL (lamT 3) 4 1*W5)<=(lamT 3-1)*(4^Z.of_nat (PL ka 3))^4.
Proof.
 intros e e5 P W W5 K HU HU9 R C0 D0 H3 HK3 HK5 HU4 HK1 HB Top TopB.
 set (G:=Z.to_N (Z.max (4096*(p4 P*p4 P)) (B0of P (dM e)))).
 pose proof (lin3h50_bridge.list_length e x 5) as Len. change (5/2)%nat with 2%nat in Len.
 pose proof (four_point ka w a b w' c0 x U3 K3 4 (rowList e (x 0%nat) 5) G U' U5 K5) as T.
 cbv zeta in T. fold e e5 P W in T. rewrite Len in T. change (2-1)%nat with 1%nat in T. fold W5 in T.
 assert (Ri:rich P G) by (unfold rich,G;lia).
 assert (G0:readyGap e (rowList e (x 0%nat) 5,G,None,None)).
 { unfold readyGap,lin3e34_tr.GI. fold P. unfold G. lia. }
 destruct (T K HU HU9 R C0 D0 (lin3h50_bridge.ladder_list e W x U3 K3 R 4) ltac:(lia) ltac:(lia) ltac:(lia) Ri G0 HK5 Top)
   as (R1 & Pt).
 assert (Ch:lin3e41_tow.ChD e e5) by exact (lin3e267_class.ch45_K ka (ka+9) (S (ka+9)) w a b w' ltac:(lia)).
 assert (R1':rowRect e5 W5 (childClock e (x 0%nat)) U5 K5).
 { apply (rect_clock e e5 W5 _ (x 0%nat) U5 K5 Ch R1).
   exact (lin3h52_entry.xin_clock e W x U3 K3 R 0%nat 0%nat G ltac:(lia) ltac:(lia)). }
 split;[exact R1'|].
 pose proof (lin3h50_bridge.ladder_list e5 W5 _ U5 K5 R1' 4) as L1.
 pose proof (lin3h50_bridge.list_length e5 (childClock e (x 0%nat)) 5) as Len1. change (5/2)%nat with 2%nat in Len1.
 destruct (rowList e5 (childClock e (x 0%nat) 0%nat) 5) as [|v0 [|v1 rest]];[discriminate Len1|discriminate Len1|].
 destruct L1 as (_ & M1 & _).
 pose proof (Pt 4%nat 1%nat v1 B ltac:(lia) HU4 HK1 HB TopB M1) as Q.
 unfold lin3h32_line.massG in M1. rewrite M1 in Q. exact Q.
Qed.
Section ChainX.
Variables (ka i0:nat) (cl:lin3e15_ucls.ucl) (h0 kc0 jc0 kk0:nat) (fa fb fw:nat->nat).
Variables (W0:Z) (x0:nat->Z) (Uf Kf:nat->nat) (Bf:nat->Z).
Local Notation rowX := (rowT ka i0 cl h0 kc0 jc0 kk0 fa fb fw).
Local Notation WX := (WT ka i0 cl h0 kc0 jc0 kk0 fa fb fw W0).
Local Notation XX := (XT ka i0 cl h0 kc0 jc0 kk0 fa fb fw x0).
Local Notation invX := (rectInv ka i0 cl h0 kc0 jc0 kk0 fa fb fw W0 x0 Uf Kf Bf).
Definition stepX (j:nat) : Prop :=
 (Kf (S j)<=Uf (S j))%nat /\ (4<=Uf (S j))%nat /\ (1<=Kf (S j))%nat /\
 (12+4*Uf (S j)<=Uf j)%nat /\ (6+2*Uf (S j)<=Kf j)%nat /\ 1<=Bf (S j) /\
 8192*dlam (rowX j)^8*(1*cfL (dlam (rowX (S j))) (Uf (S j)) (Kf (S j)))<=Bf j /\
 8192*dlam (rowX j)^8*(Bf (S j)*cfL (dlam (rowX (S j))) 4 1)<=Bf j.
Theorem chain_exact J :
 (6<=ka)%nat -> (2<=i0)%nat -> (i0+J<=100)%nat -> invX 0%nat ->
 (forall j, (j<J)%nat -> stepX j) -> (mZ (childH ka (i0+J)) | 15*W0) ->
 forall j, (j<=J)%nat -> invX j.
Proof.
 intros K6 I0 IJ B0 St Dv. induction j as [|j IH];intro Hj;[exact B0|].
 destruct (IH ltac:(lia)) as (R & Sm).
 destruct (St j ltac:(lia)) as (HK1 & HU4 & HK0 & HU & HK & HB1 & Cor & Hand).
 destruct (row_shape ka i0 cl h0 kc0 jc0 kk0 fa fb fw j) as (c & h & a & b & w & E).
 assert (DW:(15*W0 | 15*WX j)) by (apply Z.mul_divide_mono_l;exact (WT_div ka i0 cl h0 kc0 jc0 kk0 fa fb fw W0 x0 Uf Kf Bf j)).
 assert (D2:(mZ (childH ka (S (i0+j))) | 15*WX j)).
 { apply (Z.divide_trans _ (15*W0));[|exact DW]. apply (Z.divide_trans _ (mZ (childH ka (i0+J))));[|exact Dv].
   apply mZ_div. unfold childH,lin3e270_range.span. lia. }
 assert (D1:(mZ (span ka (S (i0+j))) | 15*WX j)).
 { apply (Z.divide_trans _ (mZ (childH ka (S (i0+j)))));[|exact D2]. apply mZ_div. unfold childH. lia. }
 pose proof (next_exact ka (i0+j) c h a b w (fa j) (fb j) (fw j) (WX j) (XX j) (Uf j) (Kf j) (Uf (S j)) (Kf (S j)) (Bf j)) as T.
 cbv zeta in T. rewrite <-E in T.
 change (towerD ka (S (i0+j)) (fa j) (fb j) (fw j)) with (rowX (S j)) in T.
 destruct (T K6 ltac:(lia) R Sm HK1 HU4 HK0 Cor D1 D2 HU HK) as (R1 & Nx).
 unfold rectInv. rewrite Nat.add_succ_r. split;[exact R1|exact (Nx (Bf (S j)) HB1 Hand)].
Qed.
End ChainX.
Definition UfN (J j:nat) : nat := 13*4^(J-j)-4.
Definition KfN (J j:nat) : nat := 7*4^(J-j)-3.
Definition AxN (J j:nat) : nat := 27*4^(S (S J))+15*(J-j)+13-16*4^(S (S j)).
Definition BxN (J j:nat) : nat := 13*4^(S (S J))-8*4^(S (S j)).
Definition BfN (J j:nat) : Z := 2^Z.of_nat (AxN J j)*lam3^Z.of_nat (BxN J j).
Lemma bn_p2 J j : P2 (AxN J j) (BxN J j) (BfN J j).
Proof.
 unfold P2,BfN. pose proof lam3_one. split;[|apply Z.le_refl].
 apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;lia.
Qed.
Lemma bn_one J j : 1<=BfN J j.
Proof.
 unfold BfN. pose proof lam3_one as L.
 assert (A:1<=2^Z.of_nat (AxN J j)) by (apply (Z.pow_le_mono_r 2 0);lia).
 assert (B:1<=lam3^Z.of_nat (BxN J j)).
 { apply (Z.le_trans _ (1^Z.of_nat (BxN J j)));[rewrite Z.pow_1_l;lia|apply Z.pow_le_mono_l;lia]. }
 nia.
Qed.
Local Open Scope nat_scope.
Lemma an1 p q c : 1<=p -> 16<=q ->
 13+8*(2*q)+(0+(2*(7*p-3)+(13*p-4)*(2*(4*q)))) <= 27*(4*(p*q))+15*S c+13-16*q.
Proof.
 intros Hp Hq. destruct p as [|p];[lia|]. replace (13*S p-4) with (13*p+9) by lia.
 replace (7*S p-3) with (7*p+4) by lia.
 replace ((13*p+9)*(2*(4*q))) with (104*(p*q)+72*q) by ring.
 replace (S p*q) with (p*q+q) by ring. assert (Z:16*p<=p*q) by nia. revert Z. generalize (p*q). intros z Z. lia.
Qed.
Lemma an2 p q : 1<=p -> 16<=q -> 0+8*q+(0+(0+(13*p-4)*(4*q))) <= 13*(4*(p*q))-8*q.
Proof.
 intros Hp Hq. destruct p as [|p];[lia|]. replace (13*S p-4) with (13*p+9) by lia.
 replace ((13*p+9)*(4*q)) with (52*(p*q)+36*q) by ring.
 replace (S p*q) with (p*q+q) by ring. generalize (p*q). intro z. lia.
Qed.
Lemma an3 p q c : 1<=p -> 16<=q ->
 13+8*(2*q)+(27*(4*(p*q))+15*c+13-16*(4*q)+(2*1+4*(2*(4*q)))) <= 27*(4*(p*q))+15*S c+13-16*q.
Proof.
 intros Hp Hq. destruct p as [|p];[lia|]. replace (S p*q) with (p*q+q) by ring. generalize (p*q). intro z. lia.
Qed.
Lemma an4 p q : 1<=p -> 16<=q -> 0+8*q+(13*(4*(p*q))-8*(4*q)+(0+4*(4*q))) <= 13*(4*(p*q))-8*q.
Proof.
 intros Hp Hq. destruct p as [|p];[lia|]. replace (S p*q) with (p*q+q) by ring. generalize (p*q). intro z. lia.
Qed.
Local Close Scope nat_scope.
Lemma slack_exact J j : (j<J)%nat ->
 let l:=lamT (S (S (S j))) in let l1:=lamT (S (S (S (S j)))) in
 8192*l^8*(1*cfL l1 (UfN J (S j)) (KfN J (S j)))<=BfN J j /\
 8192*l^8*(BfN J (S j)*cfL l1 4 1)<=BfN J j.
Proof.
 intros Hj l l1.
 pose proof (lin3h41_four.lam_low (S (S (S j)))) as L. pose proof (lin3h41_four.lam_low (S (S (S (S j))))) as L1.
 fold l in L. fold l1 in L1.
 assert (C13:P2 13 0 8192) by (apply p2_const;change (Z.of_nat 13) with 13;lia).
 pose proof (p2_pow 8 _ _ _ (lam_p2w (S (S j)))) as E8. change (Z.of_nat 8) with 8 in E8. fold l in E8.
 pose proof (lam_p2w (S (S (S j)))) as P1. fold l1 in P1.
 set (c:=(J-S j)%nat). assert (EJ:J=(S j+c)%nat) by (unfold c;lia).
 assert (E1:(4^(S (S J))=4*(4^c*4^(S (S j))))%nat).
 { rewrite EJ. replace (S (S (S j+c))) with (S (c+S (S j))) by lia. rewrite Nat.pow_succ_r',Nat.pow_add_r. reflexivity. }
 assert (E3:(4^(S (S (S j)))=4*4^(S (S j)))%nat) by apply Nat.pow_succ_r'.
 assert (E4:(4^(J-S j)=4^c)%nat) by reflexivity.
 assert (Q16:(16<=4^(S (S j)))%nat).
 { rewrite !Nat.pow_succ_r'. pose proof (pow4_one j). lia. }
 pose proof (pow4_one c) as P1c.
 split.
 - assert (HK:(KfN J (S j)<=UfN J (S j))%nat) by (unfold KfN,UfN;rewrite E4;lia).
   pose proof (p2_cf _ _ l1 (UfN J (S j)) (KfN J (S j)) ltac:(lia) P1 HK) as F.
   pose proof (p2_mul _ _ _ _ _ _ (p2_mul _ _ _ _ _ _ C13 E8) (p2_mul _ _ _ _ _ _ p2_one F)) as X.
   unfold BfN. apply (p2_under _ _ (AxN J j) (BxN J j) _ X).
   + unfold AxN,UfN,KfN. rewrite E1,E3,E4. replace (J-j)%nat with (S c) by lia. exact (an1 _ _ c P1c Q16).
   + unfold BxN,UfN. rewrite E1,E3,E4. exact (an2 _ _ P1c Q16).
 - pose proof (p2_cf _ _ l1 4 1 ltac:(lia) P1 ltac:(lia)) as F.
   pose proof (p2_mul _ _ _ _ _ _ (p2_mul _ _ _ _ _ _ C13 E8) (p2_mul _ _ _ _ _ _ (bn_p2 J (S j)) F)) as X.
   unfold BfN at 2. apply (p2_under _ _ (AxN J j) (BxN J j) _ X).
   + unfold AxN. rewrite E1,E3. replace (J-j)%nat with (S c) by lia. replace (J-S j)%nat with c by reflexivity.
     exact (an3 _ _ c P1c Q16).
   + unfold BxN. rewrite E1,E3. exact (an4 _ _ P1c Q16).
Qed.
Theorem step_exact ka cl h0 kc0 jc0 kk0 fa fb fw J j : (j<J)%nat ->
 stepX ka 2 cl h0 kc0 jc0 kk0 fa fb fw (UfN J) (KfN J) (BfN J) j.
Proof.
 intro Hj. unfold stepX. rewrite !row_lam.
 destruct (slack_exact J j Hj) as (S1 & S2).
 pose proof (pow4_one (J-S j)) as P1c.
 assert (E2:(4^(J-j)=4*4^(J-S j))%nat) by (replace (J-j)%nat with (S (J-S j)) by lia;apply Nat.pow_succ_r').
 split;[unfold KfN,UfN;lia|]. split;[unfold UfN;lia|]. split;[unfold KfN;lia|].
 split;[unfold UfN;rewrite E2;lia|]. split;[unfold UfN,KfN;rewrite E2;lia|].
 split;[exact (bn_one J (S j))|]. exact (conj S1 S2).
Qed.
Lemma root_cornerN J mm U' : (27*4^(S (S J))+15*J<=147*mm)%nat -> (13*4^(S (S J))+mm<=U')%nat ->
 2^40*lamT 2^8*(1*(cfL (lamT 3) (UfN J 0) (KfN J 0)*(cfL (lamT 2) 4 1*coefAt 4 1)))<=wt U'.
Proof.
 intros Hm HU. pose proof (lin3h41_four.lam_low 2) as L4. pose proof (lin3h41_four.lam_low 3) as L5.
 assert (C40:P2 40 0 (2^40)) by (apply p2_const;change (Z.of_nat 40) with 40;lia).
 pose proof (p2_pow 8 _ _ _ p2_lam4) as E4. change (Z.of_nat 8) with 8 in E4.
 pose proof (pow4_one J) as P1.
 assert (HK:(KfN J 0<=UfN J 0)%nat) by (unfold KfN,UfN;rewrite Nat.sub_0_r;lia).
 pose proof (p2_cf _ _ (lamT 3) (UfN J 0) (KfN J 0) ltac:(lia) p2_lam5 HK) as F5.
 pose proof (p2_cf _ _ (lamT 2) 4 1 ltac:(lia) p2_lam4 ltac:(lia)) as F4.
 pose proof (coef_sharp 4 1 ltac:(lia)) as F2.
 pose proof (p2_mul _ _ _ _ _ _ (p2_mul _ _ _ _ _ _ C40 E4) (p2_mul _ _ _ _ _ _ p2_one (p2_mul _ _ _ _ _ _ F5 F4))) as X.
 match type of X with P2 ?A ?B _ =>
   pose proof (under_wt A B (2*1) mm 4 _ _ X F2) as Y;
   assert (HA:(A+2*1<=147*mm)%nat);
   [revert Hm;unfold UfN,KfN;rewrite Nat.sub_0_r,!Nat.pow_succ_r';lia|];
   assert (HB:(4+B+mm<=U')%nat);
   [revert HU;unfold UfN;rewrite Nat.sub_0_r,!Nat.pow_succ_r';lia|] end.
 specialize (Y HA). eapply Z.le_trans;[|exact (wt_mono _ _ HB)].
 match goal with |- ?l<=_ => match type of Y with ?r<=_ => replace l with r by ring end end. exact Y.
Qed.
Lemma root_slackN J mm U' : (27*4^(S (S J))+15*J<=147*mm)%nat -> (13*4^(S (S J))+mm<=U')%nat ->
 2^40*lamT 2^8*(BfN J 0*(cfL (lamT 3) 4 1*(cfL (lamT 2) 4 1*coefAt 4 1)))<=wt U'.
Proof.
 intros Hm HU. pose proof (lin3h41_four.lam_low 2) as L4. pose proof (lin3h41_four.lam_low 3) as L5.
 assert (C40:P2 40 0 (2^40)) by (apply p2_const;change (Z.of_nat 40) with 40;lia).
 pose proof (p2_pow 8 _ _ _ p2_lam4) as E4. change (Z.of_nat 8) with 8 in E4.
 pose proof (pow4_one J) as P1.
 pose proof (p2_cf _ _ (lamT 3) 4 1 ltac:(lia) p2_lam5 ltac:(lia)) as F5.
 pose proof (p2_cf _ _ (lamT 2) 4 1 ltac:(lia) p2_lam4 ltac:(lia)) as F4.
 pose proof (coef_sharp 4 1 ltac:(lia)) as F2.
 pose proof (p2_mul _ _ _ _ _ _ (p2_mul _ _ _ _ _ _ C40 E4) (p2_mul _ _ _ _ _ _ (bn_p2 J 0) (p2_mul _ _ _ _ _ _ F5 F4))) as X.
 match type of X with P2 ?A ?B _ =>
   pose proof (under_wt A B (2*1) mm 4 _ _ X F2) as Y;
   assert (HA:(A+2*1<=147*mm)%nat);
   [revert Hm;unfold AxN;rewrite Nat.sub_0_r;change (4^2)%nat with 16%nat;rewrite !Nat.pow_succ_r';lia|];
   assert (HB:(4+B+mm<=U')%nat);
   [revert HU;unfold BxN;change (4^2)%nat with 16%nat;rewrite !Nat.pow_succ_r';lia|] end.
 specialize (Y HA). eapply Z.le_trans;[|exact (wt_mono _ _ HB)].
 match goal with |- ?l<=_ => match type of Y with ?r<=_ => replace l with r by ring end end. exact Y.
Qed.
Theorem tower_exact ka w J mm U' (x:nat->Z) :
 let e:=e4 ka w in
 let W5:=factor (dP e) (lamT 2)*(cfL (lamT 2) 4 1*W4 ka (coefAt 4 1)) in
 (9<=ka<=17)%nat -> (J<=30)%nat -> (27*4^(S (S J))+15*J<=147*mm)%nat -> (13*4^(S (S J))+mm<=U')%nat ->
 RL ka (4*U'+24)%nat -> RL ka (4*(U'+9)+24)%nat ->
 rowRect e (W4 ka (coefAt 4 1)) x (52*4^J-4) (26*4^J-2) ->
 forall j, (j<=J)%nat ->
 rectInv ka 2 lin3e40_x.ucf3A (ka+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat)
   W5 (childClock e (x 0%nat)) (UfN J) (KfN J) (BfN J) j.
Proof.
 intros e W5 K HJ Hm HU RL1 RL2 R3.
 pose proof (pow4_one J) as P1.
 assert (E0:(4^(J-0)=4^J)%nat) by (rewrite Nat.sub_0_r;reflexivity).
 destruct (four_exact ka w 0 0 0 (coefAt 4 1) x (52*4^J-4) (26*4^J-2) U' (UfN J 0) (KfN J 0) (BfN J 0)
   K RL1 RL2 R3 (Z.lt_le_incl _ _ (coef_pos 4 1)) (coef_div 4 1)
   ltac:(unfold UfN;rewrite E0;lia) ltac:(unfold UfN;rewrite E0;lia)
   ltac:(unfold UfN,KfN;rewrite E0;lia) ltac:(unfold UfN;rewrite E0;lia) ltac:(unfold KfN;rewrite E0;lia)
   (bn_one J 0) (root_cornerN J mm U' Hm HU) (root_slackN J mm U' Hm HU)) as (R4 & Sm).
 apply (chain_exact ka 2 lin3e40_x.ucf3A (ka+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat)
   W5 (childClock e (x 0%nat)) (UfN J) (KfN J) (BfN J) J ltac:(lia) ltac:(lia) ltac:(lia)).
 - split;[exact R4|exact Sm].
 - intros j Hj. exact (step_exact ka _ _ _ _ _ _ _ _ J j Hj).
 - apply unit_aligned. unfold lin3e581_range.childH,lin3e270_range.span. lia.
Qed.
