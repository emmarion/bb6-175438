(* lin3ya4_prod2, by hand (stage lin3ya4): THE CHILD PRODUCT AT AN OCCUPIED ROOT, C = 3 mod 4, OVER A ROW TWO THAT IS NOT PAID (or paid with a full first turn), the pair lin3ya4_prod.rootK refuses.
   lateG st : route, st (its First part never asked for), the root kinds Low, Mid, High at C = 3 mod 4, twoK (row two at x odd, x = 2 mod 4, or tight with 2(8k+64) <= x), tailK (rows from three up).
   No test of the marker at the late date, none of the root's gap, no pairing of root and row two.  late_kid : one branch for lin3ya0_free.orR.
   Refused here: row two at x = 0 mod 4 (SZero).  No level cap; no level, no step bound. *)
From BusyCoq Require BB62 TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e699_guard lin3y03_num lin3ya0_z_y03_num lin3y03_level lin3xs6_z_y03_level lin3ya0_z_y03_level lin3w48_fast lin3ya0_z_w48_fast lin3xe2_num lin3xs4_reg lin3ya0_free.
From L3 Require lin3ya0_width lin3xs4_over lin3xh0_reg lin3e83_law lin3e223_place lin3e257_measured lin3e41_tow lin3e671_law lin3e668_law lin3e653_start lin3e772_index lin3e773_lower lin3e669_origin lin3e9_unit lin3i08_join lin3xe3_root lin3w22_mid lin3x05_guard lin3x05_case lin3xo5_root lin3x05_child lin3xv2_kid lin3w48_c_w12_level lin3ya0_z_w48_c_w24_two lin3ya3_z_xt3_floorodd lin3ya0_z_w48_c_w17_step lin3ya8_z_xt3_kid lin3x04_dec lin3xt3_two lin3xs4_kid lin3ya8_z_xs4_kid lin3ya6_k3 lin3f27_fold lin3ya4_prop lin3ya4_rows lin3ya4_late lin3ya4_ltwo.
From L3 Require Import lin3ya4_prod.
Local Open Scope nat_scope.
Unset Lia Cache.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Local Notation horizonX := lin3e653_start.horizonX.
Local Notation contact := lin3x05_guard.contact.
Local Notation upperP := lin3e223_place.upperP.
Local Notation bigT := lin3w48_c_w12_level.bigT.
Theorem cap_four k : 7<=k -> (contact k<=4*4^Z.of_nat (upperP k))%Z -> (contact k<=lin3e9_unit.AP (lin3e41_tow.dP (lin3e257_measured.lowD k 3)))%Z.
Proof.
 intros K X4. pose proof (proj1 (proj2 (proj1 (lin3e669_origin.bottom_ready k K)))) as Reg.
 pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (upperP k)) ltac:(clear;lia) ltac:(clear;lia)) as Pw. pose proof (lin3xe3_root.big_up k K) as B. pose proof (lin3w22_mid.upper_big k K) as U.
 refine (Z.le_trans _ _ _ X4 (proj1 (lin3e773_lower.retry_limits _ _ Reg _))). change (lin3e41_tow.dP (lin3e257_measured.lowD k 3)) with (upperP k).
 unfold lin3e773_lower.retryPrice. cbv zeta. split;[clear -Pw;lia|]. right. unfold lin3e772_index.chargeAt. rewrite ?lin3i08_join.root_scale. change (lin3e41_tow.dP (lin3e257_measured.lowD k 3)) with (upperP k). clear -Pw B U. split;lia.
Qed.
Theorem root_four k r : 7<=k -> rootDate k mod 4=3 -> (r=Low \/ r=Mid \/ r=High) -> rootP k r -> (contact k<=4*4^Z.of_nat (upperP k))%Z.
Proof.
 intros K M R RP. unfold rootP in RP. cbv zeta in RP. destruct R as [-> |[-> | ->]].
 - exact (lin3x05_case.low_four k RP).
 - exact (lin3x05_case.middle_four k K RP).
 - exact (proj2 (proj2 (lin3xo5_root.high_facts3 k K M RP))).
Qed.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Definition lateK (k:nat) (r:rootKind) (C U:Z) (kd:secKind) : bool := (C mod 4=?3)%Z &&& (match r with Low | Mid | High => true | _ => false end) &&&
 (match kd with SOdd | SEven => true | STight => bigT k U | _ => false end).
Theorem two_kinds n z F U kd : let k:=level n in k=z+7 -> Z.of_nat (finalK k)=F -> 16<=rootDate k -> rootDate k mod 4=3 -> (contact k<=4*4^Z.of_nat (upperP k))%Z ->
 twoK k (scaleT k) F U kd=true -> (match kd with SOdd | SEven => true | STight => bigT k U | _ => false end)=true ->
 Z.of_nat (horizonX k)=U /\ lin3e786_test.secondOK k=true /\ exists mg fr,(22<=mg<=23)%Z /\ lin3ya4_late.TwoLate n mg fr.
Proof.
 intros k Kz EF C16 M X4 T Lk. assert (K:7<=k) by (clear -Kz;lia). pose proof (scale_ok k) as EX.
 destruct (two_kid n z F U kd Kz EF T) as (E2 & S2 & _). fold k in E2,S2. split;[exact E2|]. split;[exact S2|].
 assert (Rg:forall v,(22<=21+lin3f27_link.botMg v<=23)%Z) by (intro v;pose proof (lin3f27_fold.botMg_bound v);lia).
 destruct kd;cbn [twoK] in T;try discriminate Lk.
 - apply both in T. destruct T as (Dn & T). apply Z.leb_le in Dn. rewrite lin3ya3_z_xt3_floorodd.odd20_eq in T.
   destruct (lin3ya3_z_xt3_floorodd.odd20_facts k (scaleT k) F U K EX EF T) as (_ & Tl & _ & Od & Ok & J & Big & Pd & Ma & Mb).
   assert (O:lin3xt3_two.oddTwo k).
   { split;[exact Tl|]. split;[exact Od|]. split;[exact Ok|]. split;[clear -E2 EF Dn;lia|]. split;[exact Big|]. split;[exact Pd|]. split;[exact Ma|exact Mb]. }
   do 2 eexists. split;[|exact (lin3ya4_ltwo.odd_late n z Kz C16 M X4 O)]. exact (Rg _).
 - assert (Ld:lin3x04_dec.lowDec k).
   { destruct (lowF k (scaleT k) F U) eqn:L.
     - rewrite low_eq in L. destruct (lin3ya0_z_w48_c_w17_step.low_facts k (scaleT k) F U K EX EF L) as (_ & _ & _ & Ld). exact Ld.
     - rewrite lin3ya8_z_xt3_kid.low3_eq in T. destruct (lin3ya8_z_xt3_kid.low3_facts k (scaleT k) F U K EX EF T) as (_ & _ & _ & Ld). exact Ld. }
   do 2 eexists. split;[|exact (lin3ya4_ltwo.low_late n z Kz C16 M X4 Ld)]. exact (Rg _).
 - rewrite paid_eq in T. destruct (lin3ya0_z_w48_c_w24_two.paid_facts k (scaleT k) F U K EX EF T) as (_ & St & _ & T5 & EP).
   assert (Bg:2*(8*k+64)<=horizonX k) by (unfold lin3w48_c_w12_level.bigT in Lk;apply Z.leb_le in Lk;clear -Lk E2;lia).
   do 2 eexists. split;[|exact (lin3ya4_ltwo.tight_late n z Kz C16 M X4 St T5 EP Bg)]. exact (Rg _).
Qed.
Theorem head_kinds n z fi mg fr : let k:=level n in k=z+7 -> (64<=lin3e83_law.pK k)%Z -> rootDate k mod 4=3 -> (contact k<=4*4^Z.of_nat (upperP k))%Z -> lin3ya4_late.TwoLate n mg fr -> lin3ya4_prop.HeadK n fi lin3ya4_prop.none lin3ya4_prop.none mg fr.
Proof.
 intros k Kz Pk M X4 Two. assert (K:7<=k) by (clear -Kz;lia). destruct (sizes_k n z Kz) as (C12 & _). fold k in C12.
 pose proof (odd_of _ _ M (or_intror eq_refl)) as Od. pose proof (Z.pow_nonneg 4 (Z.of_nat (upperP k)) ltac:(clear;lia)) as Pw.
 right. left. split;[exact Od|]. split;[exact (cap_four k K X4)|]. split;[exact (lin3xv2_kid.occ_gap_always k K Pk Od)|].
 split;[exact (lin3ya4_late.enter_three n K M (lin3ya6_k3.three_price k K M (lin3ya6_k3.wide_charge k K ltac:(clear -X4 Pw;lia))) X4)|].
 intros TD hh cb (C0 & _) St. exists (6*upperP k+18). split;[exact (le_n _)|]. exact (lin3ya4_late.head_late n z TD hh cb mg fr Kz C0 St M C12 X4 Two).
Qed.
Definition lateG (st:kidStop) (n0 z:nat) (t:ProdLevel) : bool := let k:=level (S n0) in let X:=scaleT k in let F:=((pC t-12)/4)%Z in
 Nat.eqb k (z+7) &&& Nat.leb 1 z &&& Nat.eqb (k mod 4) 0 &&& lateK k (pR t) (pC t) (fst (pTwo t)) (snd (pTwo t)) &&& st n0 false (pS t) (pQ t) &&& rootT k (pR t) (pC t) &&&
 twoK k X F (fst (pTwo t)) (snd (pTwo t)) &&& lin3ya4_rows.tailK k z X (fst (pTwo t)) (pRows t).
Theorem late_step st : kidStopSound st -> forall n0 z t (src:Q*tape),c0 -[tm]->+ src -> entryF n0 z src -> lateG st n0 z t=true -> lin3ya8_z_xs4_kid.lineStep (S n0) z src.
Proof.
 intros Ss n0 z t src Start Nx H. unfold lateG in H. cbv zeta in H. set (k:=level (S n0)) in *.
 do 7 (apply both in H;let A:=fresh "A" in destruct H as (H & A)). rename A into Rw,A0 into Tw,A1 into Rt,A2 into St,A3 into Lk,A4 into K4,A5 into Z1.
 apply Nat.eqb_eq in H,K4. rename H into Kz. apply Nat.leb_le in Z1. assert (K:7<=k) by (clear -Kz;lia).
 unfold lateK in Lk. apply both in Lk. destruct Lk as (Lk & Kd). apply both in Lk. destruct Lk as (M & R).
 destruct (sizes_k (S n0) z Kz) as (C12 & C20 & Cq & Big). fold k in C12,C20,Cq,Big. destruct (root_ok k _ _ K Rt) as (V & Pk & RP).
 pose proof (date4 k (pC t) 3 V M) as M3. pose proof (final_ok k (pC t) ltac:(clear -V C12;lia) V) as EF.
 assert (R3:pR t=Low \/ pR t=Mid \/ pR t=High) by (destruct (pR t);try discriminate R;tauto).
 pose proof (root_four k (pR t) K M3 R3 RP) as X4.
 destruct (two_kinds (S n0) z _ _ _ Kz EF ltac:(fold k;clear -C20;lia) M3 X4 Tw Kd) as (E2 & S2 & mg & fr & Mg & Two).
 destruct (Ss n0 z false Kz K4 Z1 Pk Cq Big _ _ St) as (hh & cb & SM).
 exact (lin3ya4_prop.child_level n0 z false hh cb _ _ mg fr src Kz K4 Z1 SM (head_kinds (S n0) z false mg fr Kz Pk M3 X4 Two) (lin3ya4_rows.rows_kid (S n0) z _ _ Kz E2 S2 Rw mg fr _ _ Mg) Start Nx).
Qed.
Lemma late_route st n0 z t : lateG st n0 z t=true -> level (S n0) mod 4=0.
Proof. intro H. unfold lateG in H. cbv zeta in H. do 5 (apply both in H;destruct H as (H & _)). apply both in H. exact (proj1 (Nat.eqb_eq _ _) (proj2 H)). Qed.
Definition lateAny (st:kidStop) (n0 z:nat) (t:lin3xh0_reg.anyLevel) : bool :=
 match t with lin3xh0_reg.Reg r => lateG st n0 z (lin3xs4_over.prodOf r) | lin3xh0_reg.Uni r => lateG st n0 z (lin3xs4_over.prodOfU r) | _ => false end.
Theorem lateAny_kid st : kidStopSound st -> kidSoundF (lateAny st).
Proof.
 intro Ss. apply kid_seam. intros n0 z t src Sr En T _. destruct t as [r|r|r];cbn [lateAny] in T;[|discriminate T|];exact (late_step st Ss n0 z _ src Sr En T).
Qed.
Theorem lateAny_reg st : regSoundF (lateAny st).
Proof. intros n0 z t src Sr En T M. exfalso. destruct t as [r|r|r];cbn [lateAny] in T;[|discriminate T|];exact (M (late_route st n0 z _ T)). Qed.
End WidthS.
