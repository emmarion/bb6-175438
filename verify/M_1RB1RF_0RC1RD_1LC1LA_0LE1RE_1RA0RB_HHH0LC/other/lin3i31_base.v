From L3 Require lin3e267_class lin3e270_range lin3e27_geo lin3e288_reserve lin3e302_pure lin3e34_tr lin3e38_lvl lin3e39_inst lin3e40_x lin3e41_tow lin3e525_tick lin3e570_ready lin3e570_row lin3e581_range lin3e93_sweep lin3e9_inv lin3h17_e546_gate lin3h22_values lin3h30_ladder lin3h32_band lin3h32_line lin3h36_four lin3h41_four lin3h42_rect lin3h50_bridge lin3h52_entry lin3h53_three lin3h57_corner lin3h63_point lin3i27_rect lin3i31_slack.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e93_sweep lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e288_reserve lin3h30_ladder lin3e39_inst lin3e9_inv lin3e34_tr lin3e27_geo lin3h17_e546_gate lin3e525_tick lin3h22_values lin3e302_pure lin3e38_lvl lin3h32_band lin3h32_line.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
From L3 Require Import lin3e581_range lin3e267_class lin3e270_range lin3h36_four lin3h41_four lin3h42_rect.
Local Open Scope Z_scope.
Local Notation RL := (@lin3h17_e546_gate.rootLimit true).
From L3 Require Import lin3h63_point lin3h57_corner lin3i27_rect lin3i31_slack.
Local Open Scope Z_scope.
Local Notation rowRect := lin3h42_rect.rowRect.
Local Notation cfL := lin3h32_line.cfL.
Local Notation readyGap := lin3e525_tick.readyGap.
Local Notation rich := lin3e288_reserve.rich.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation rowList := lin3e570_row.rowList.
Local Notation PL := lin3e38_lvl.PL.
Theorem four_base ka w a b w' c0 x U3 K3 U' U5 K5 B :
 let e:=e4 ka w in let e5:=lin3e267_class.d5K ka a b w' in let P:=dP e in let W:=W4 ka c0 in
 let W5:=factor P (lamT 2)*(cfL (lamT 2) 4 1*W) in
 (9<=ka<=17)%nat -> RL ka (4*U'+24)%nat -> RL ka (4*(U'+9)+24)%nat ->
 rowRect e W x U3 K3 -> 0<=c0 -> (lam2^2 | c0) ->
 (16+4*U5<=U3)%nat -> (6+2*U5<=K3)%nat -> (K5<=U5)%nat -> (4<=U5)%nat -> (1<=K5)%nat -> 1<=B ->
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
 assert (R1':rowRect e5 W5 (childClock e (x 0%nat)) U5 K5).
 { apply (lin3h53_three.rect_ext _ _ _ _ _ _ R1). intros m Hm.
   exact (lin3h52_entry.xin_clock e W x U3 K3 R 0%nat m G ltac:(lia) ltac:(lia)). }
 split;[exact R1'|].
 pose proof (lin3h50_bridge.ladder_list e5 W5 _ U5 K5 R1' 4) as L1.
 pose proof (lin3h50_bridge.list_length e5 (childClock e (x 0%nat)) 5) as Len1. change (5/2)%nat with 2%nat in Len1.
 destruct (rowList e5 (childClock e (x 0%nat) 0%nat) 5) as [|v0 [|v1 rest]];[discriminate Len1|discriminate Len1|].
 destruct L1 as (_ & M1 & _).
 pose proof (Pt 4%nat 1%nat v1 B ltac:(lia) HU4 HK1 HB TopB M1) as Q.
 unfold lin3h32_line.massG in M1. rewrite M1 in Q. exact Q.
Qed.
Lemma next_div k l : 0<=k -> (4^k | l) -> (4^(k*2) | lamNext l).
Proof.
 intros K [t E]. unfold lamNext. generalize (muL l). intro m. rewrite E. exists ((t*m)^2).
 rewrite Z.pow_mul_r by lia. ring.
Qed.
Lemma lam4_div : (4^32 | lamT 2).
Proof.
 assert (A:(4^8 | lam2)) by (exists 1042441;reflexivity).
 pose proof (next_div 8 _ ltac:(lia) A) as B. pose proof (next_div (8*2) _ ltac:(lia) B) as C.
 exact C.
Qed.
Lemma unit_aligned ka c0 F h : (h<=95)%nat -> (mZ h | 15*(F*(cfL (lamT 2) 4 1*W4 ka c0))).
Proof.
 intro H. destruct lam4_div as [t E].
 assert (A:(4^96 | cfL (lamT 2) 4 1)).
 { unfold cfL. change (4-1)%nat with 3%nat. change (Z.of_nat 3) with 3. generalize (muL (lamT 2)^Z.of_nat 1). intro m.
   rewrite E. exists (m*t^3). change (4^96) with ((4^32)^3). ring. }
 assert (B:(mZ h | 4^96)).
 { unfold mZ. exists (4^Z.of_nat (95-h)). rewrite <-Z.pow_add_r by lia. f_equal. lia. }
 apply Z.divide_mul_r. apply Z.divide_mul_r. apply Z.divide_mul_l. exact (Z.divide_trans _ _ _ B A).
Qed.
Lemma lin_pow J : (J<=4^J)%nat.
Proof. pose proof (Nat.pow_gt_lin_r 4 J ltac:(lia)). lia. Qed.
Lemma root_corner J U' : (19*4^(S (S J))<=U')%nat ->
 2^40*lamT 2^8*(1*(cfL (lamT 3) (UfG J 0) (KfG J 0)*(cfL (lamT 2) 4 1*coefAt 4 1)))<=wt U'.
Proof.
 intro HU. pose proof (lin3h41_four.lam_low 2) as L4. pose proof (lin3h41_four.lam_low 3) as L5.
 assert (C40:P2 40 0 (2^40)) by (apply p2_const;change (Z.of_nat 40) with 40;lia).
 pose proof (p2_pow 8 _ _ _ p2_lam4) as E4. change (Z.of_nat 8) with 8 in E4.
 pose proof (pow4_one J) as P1.
 assert (HK:(KfG J 0<=UfG J 0)%nat) by (unfold KfG,UfG;rewrite Nat.sub_0_r;lia).
 pose proof (p2_cf _ _ (lamT 3) (UfG J 0) (KfG J 0) ltac:(lia) p2_lam5 HK) as F5.
 pose proof (p2_cf _ _ (lamT 2) 4 1 ltac:(lia) p2_lam4 ltac:(lia)) as F4.
 pose proof (coef_sharp 4 1 ltac:(lia)) as F2.
 pose proof (p2_mul _ _ _ _ _ _ (p2_mul _ _ _ _ _ _ C40 E4) (p2_mul _ _ _ _ _ _ p2_one (p2_mul _ _ _ _ _ _ F5 F4))) as X.
 match type of X with P2 ?A ?B _ =>
   pose proof (under_wt A B (2*1) (4^(S (S J))) 4 _ _ X F2) as Y;
   assert (HA:(A+2*1<=147*4^(S (S J)))%nat);
   [unfold UfG,KfG;rewrite Nat.sub_0_r,!Nat.pow_succ_r';lia|];
   assert (HB:(4+B+4^(S (S J))<=U')%nat);
   [revert HU;unfold UfG;rewrite Nat.sub_0_r,!Nat.pow_succ_r';lia|] end.
 specialize (Y HA). eapply Z.le_trans;[|exact (wt_mono _ _ HB)].
 match goal with |- ?l<=_ => match type of Y with ?r<=_ => replace l with r by ring end end. exact Y.
Qed.
Lemma root_slack J U' : (19*4^(S (S J))<=U')%nat ->
 2^40*lamT 2^8*(BfG J 0*(cfL (lamT 3) 4 1*(cfL (lamT 2) 4 1*coefAt 4 1)))<=wt U'.
Proof.
 intro HU. pose proof (lin3h41_four.lam_low 2) as L4. pose proof (lin3h41_four.lam_low 3) as L5.
 assert (C40:P2 40 0 (2^40)) by (apply p2_const;change (Z.of_nat 40) with 40;lia).
 pose proof (p2_pow 8 _ _ _ p2_lam4) as E4. change (Z.of_nat 8) with 8 in E4.
 pose proof (pow4_one J) as P1. pose proof (lin_pow J) as PJ.
 pose proof (p2_cf _ _ (lamT 3) 4 1 ltac:(lia) p2_lam5 ltac:(lia)) as F5.
 pose proof (p2_cf _ _ (lamT 2) 4 1 ltac:(lia) p2_lam4 ltac:(lia)) as F4.
 pose proof (coef_sharp 4 1 ltac:(lia)) as F2.
 pose proof (p2_mul _ _ _ _ _ _ (p2_mul _ _ _ _ _ _ C40 E4) (p2_mul _ _ _ _ _ _ (bf_p2 J 0) (p2_mul _ _ _ _ _ _ F5 F4))) as X.
 match type of X with P2 ?A ?B _ =>
   pose proof (under_wt A B (2*1) (4^(S (S J))) 4 _ _ X F2) as Y;
   assert (HA:(A+2*1<=147*4^(S (S J)))%nat);
   [unfold AxG;rewrite Nat.sub_0_r;change (4^2)%nat with 16%nat;rewrite !Nat.pow_succ_r';lia|];
   assert (HB:(4+B+4^(S (S J))<=U')%nat);
   [revert HU;unfold BxG;change (4^2)%nat with 16%nat;rewrite !Nat.pow_succ_r';lia|] end.
 specialize (Y HA). eapply Z.le_trans;[|exact (wt_mono _ _ HB)].
 match goal with |- ?l<=_ => match type of Y with ?r<=_ => replace l with r by ring end end. exact Y.
Qed.
Theorem tower_rows ka w J U' (x:nat->Z) :
 let e:=e4 ka w in
 let W5:=factor (dP e) (lamT 2)*(cfL (lamT 2) 4 1*W4 ka (coefAt 4 1)) in
 (9<=ka<=17)%nat -> (J<=30)%nat -> (19*4^(S (S J))<=U')%nat ->
 RL ka (4*U'+24)%nat -> RL ka (4*(U'+9)+24)%nat ->
 rowRect e (W4 ka (coefAt 4 1)) x (UfG (S J) 0) (KfG (S J) 0) ->
 forall j, (j<=J)%nat ->
 rectInv ka 2 lin3e40_x.ucf3A (ka+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat)
   W5 (childClock e (x 0%nat)) (UfG J) (KfG J) (BfG J) j.
Proof.
 intros e W5 K HJ HU RL1 RL2 R3.
 pose proof (pow4_one J) as P1.
 assert (E1:(4^(S J-0)=4*4^J)%nat) by (rewrite Nat.sub_0_r;apply Nat.pow_succ_r').
 assert (E0:(4^(J-0)=4^J)%nat) by (rewrite Nat.sub_0_r;reflexivity).
 destruct (four_base ka w 0 0 0 (coefAt 4 1) x (UfG (S J) 0) (KfG (S J) 0) U' (UfG J 0) (KfG J 0) (BfG J 0)
   K RL1 RL2 R3 (Z.lt_le_incl _ _ (coef_pos 4 1)) (coef_div 4 1)
   ltac:(unfold UfG;rewrite E1,E0;lia) ltac:(unfold UfG,KfG;rewrite E1,E0;lia)
   ltac:(unfold UfG,KfG;rewrite E0;lia) ltac:(unfold UfG;rewrite E0;lia) ltac:(unfold KfG;rewrite E0;lia)
   (bf_one J 0) (root_corner J U' HU) (root_slack J U' HU)) as (R4 & Sm).
 apply (tower_chain ka 2 lin3e40_x.ucf3A (ka+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat)
   W5 (childClock e (x 0%nat)) (UfG J) (KfG J) (BfG J) J ltac:(lia) ltac:(lia) ltac:(lia)).
 - split;[exact R4|exact Sm].
 - intros j Hj. exact (step_ok ka _ _ _ _ _ _ _ _ J j Hj).
 - apply unit_aligned. unfold lin3e581_range.childH,lin3e270_range.span. lia.
Qed.
