(* lin3ya4_all2, by hand (stage lin3ya4): THE WIDER CHILD CHECKER kidW2, for lin3ya1's list in place of kidW.  kidW and its record are unchanged; kidW_in : what kidW accepts kidW2 accepts.
   New against kidW: the stop quadT in the product (allS2); the root behind the shorter child with EVERY stop of the child (rearAll, lin3ya4_rear4), the same boolean shortG as before; the occupied root at C = 3 mod 4 over a row two that is not paid (lateAny, lin3ya4_prod2).
   Refused still: row two unpaid at a date 0 mod 4 behind a root other than First, C = 3 mod 4; its other stops.  No level, no step bound. *)
From BusyCoq Require BB62 TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
From L3 Require Import lin3e221_loop lin3e699_guard lin3y03_num lin3xh0_reg lin3xs4_reg lin3ya0_free lin3ya0_z_y03_num.
From L3 Require lin3ya0_width lin3xs4_over lin3ya0_z_xp1_reg lin3ya0_z_xm8_reg lin3ya0_z_xp0_reg lin3ya3_z_xs8_test lin3ya8_z_xu9_test lin3ya5_test lin3e83_law lin3e671_law lin3exk_law lin3exk_levels lin3xu3_back lin3ya4_prop lin3ya4_rows lin3ya8_z_xs4_kid lin3ya4_rear0 lin3ya4_rear4 lin3ya4_rear5.
From L3 Require Import lin3ya4_prod lin3ya4_stops lin3ya4_stops2 lin3ya4_shortg lin3ya4_prod2 lin3ya4_all.
Local Open Scope nat_scope.
Local Notation pK := lin3e83_law.pK.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation RearStop := lin3ya4_rear0.RearStop.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
(* a stop test for roots with a sweep: it gives a RearStop, from the level alone *)
Definition rearSound (st:missStop) : Prop := forall n z,let k:=level n in k=z+7 -> k mod 4=0 -> (64<=pK k)%Z -> forall s Q,st k s Q=true -> exists hh cb,RearStop n hh cb.
Definition orM (a b:missStop) : missStop := fun k s Q => if a k s Q then true else b k s Q.
Theorem orM_sound a b : rearSound a -> rearSound b -> rearSound (orM a b).
Proof. intros HA HB n z k Kz K4 Pk s Q H. unfold orM in H. destruct (a k s Q) eqn:E;[exact (HA n z Kz K4 Pk s Q E)|exact (HB n z Kz K4 Pk s Q H)]. Qed.
Definition rearAll : missStop := fun k s Q => if lin3ya0_z_xp1_reg.oneAnyT k Q then true else if lin3ya0_z_xm8_reg.twoLeanT k Q then true else if stopT k Full Q then true else if stopT k Three Q then true else
 if stopT k FourLean Q then true else if lin3ya8_z_xu9_test.dropK k Q then true else if lin3ya0_z_xp0_reg.threeWideT k Q then true else if lin3ya3_z_xs8_test.fullT k Q then true else lin3ya5_test.quadT k Q.
Theorem rear_all : rearSound rearAll.
Proof.
 intros n z k Kz K4 Pk s Q H. assert (K:7<=k) by (clear -Kz;lia). unfold rearAll in H.
 destruct (lin3ya0_z_xp1_reg.oneAnyT k Q) eqn:E1;[do 2 eexists;exact (lin3ya4_rear4.rear_one n z Kz K4 Pk (proj2 (lin3ya0_z_xp1_reg.one_any_ok k Q K E1)))|].
 destruct (lin3ya0_z_xm8_reg.twoLeanT k Q) eqn:E2;[do 2 eexists;exact (lin3ya4_rear4.rear_two n z Kz K4 Pk (proj2 (lin3ya0_z_xm8_reg.two_lean_ok k Q K E2)))|].
 destruct (stopT k Full Q) eqn:E3;[do 2 eexists;exact (lin3ya4_rear4.rear_merge n z Kz K4 Pk (proj2 (stop_ok k Full Q K E3)))|].
 destruct (stopT k Three Q) eqn:E4;[do 2 eexists;exact (lin3ya4_rear4.rear_three n z Kz K4 Pk (proj2 (stop_ok k Three Q K E4)))|].
 destruct (stopT k FourLean Q) eqn:E5;[do 2 eexists;exact (lin3ya4_rear4.rear_four n z Kz K4 Pk (proj2 (stop_ok k FourLean Q K E5)))|].
 destruct (lin3ya8_z_xu9_test.dropK k Q) eqn:E6;[do 2 eexists;exact (lin3ya4_rear4.rear_drop n z Kz K4 Pk (proj2 (lin3ya8_z_xu9_test.drop_ok k Q K E6)))|].
 destruct (lin3ya0_z_xp0_reg.threeWideT k Q) eqn:E7;[do 2 eexists;exact (lin3ya4_rear4.rear_strip n z Kz K4 Pk (proj2 (lin3ya0_z_xp0_reg.three_wide_ok k Q K E7)))|].
 destruct (lin3ya3_z_xs8_test.fullT k Q) eqn:E8;[do 2 eexists;exact (lin3ya4_rear4.rear_full_any n z Kz K4 Pk (proj2 (lin3ya3_z_xs8_test.full_ok k Q K E8)))|].
 do 2 eexists. exact (lin3ya4_rear4.rear_quad n z Kz K4 Pk (proj2 (lin3ya5_test.quad_ok k Q K H))).
Qed.
(* lin3ya4_shortg.shortG, unchanged, with a stop of this kind *)
Theorem short_step_rear st rt : rearSound st -> rootSound rt -> forall n0 z t (src:Q*tape),c0 -[tm]->+ src -> entryF n0 z src -> shortG st rt n0 z t=true -> lin3ya8_z_xs4_kid.lineStep (S n0) z src.
Proof.
 intros Ss Rs n0 z t src Start Nx H. unfold shortG in H. cbv zeta in H. set (k:=level (S n0)) in *.
 do 9 (apply both in H;let A:=fresh "A" in destruct H as (H & A)). (* H k, A7 z, A6 route, A5 scale, A4 12, A3 mod, A2 stop, A1 root, A0 two, A rows *)
 apply Nat.eqb_eq in H,A6. apply Nat.leb_le in A7. apply Z.leb_le in A5,A4. apply Z.eqb_eq in A3. rewrite <-(scale_ok k) in A5. assert (K:7<=k) by (clear -H;lia).
 assert (Ev:Z.even (pC t)=false).
 { rewrite Zeven_mod. pose proof (Z.div_mod (pC t) 4 ltac:(discriminate)) as D. rewrite A3 in D. rewrite D. replace (4*(pC t/4)+1)%Z with (1+(2*(pC t/4))*2)%Z by ring. rewrite Z_mod_plus_full. reflexivity. }
 destruct (Rs k (pC t) K ltac:(clear -A4;lia) Ev A1) as (V & Sh). destruct (sizes_k (S n0) z H) as (C12 & _ & Cq & _).
 assert (M:rootDate k mod 4=1) by (apply Nat2Z.inj;rewrite Nat2Z.inj_mod,V;exact A3).
 destruct (two_kid (S n0) z _ _ _ H (final_ok k (pC t) A4 V) A0) as (E2 & S2 & (mg & f3 & Mg & Two) & _).
 destruct (Ss (S n0) z H A6 A5 _ _ A2) as (hh & cb & St).
 exact (lin3ya4_rear5.short_rows_rear n0 z hh cb mg f3 src H A6 A7 A5 C12 Cq M Sh St Two (lin3ya4_rows.rows_kid (S n0) z _ _ H E2 S2 A mg f3 _ _ Mg) Start Nx).
Qed.
Theorem shortRear_kid st rt : rearSound st -> rootSound rt -> kidSoundF (shortAny st rt).
Proof. intros Ss Rs. apply kid_seam. intros n0 z t src St En T _. destruct t as [r|r|r];cbn [shortAny] in T;[|discriminate T|];exact (short_step_rear st rt Ss Rs n0 z _ src St En T). Qed.
(* THE MERGED CHECKER *)
Definition kidW2 : nat->nat->anyLevel->bool := orR kidW (orR (kidAny allS2) (orR (shortAny rearAll lin3exk_levels.shortT) (lateAny allS2))).
Theorem kidW2_kid : kidSoundF kidW2.
Proof. exact (orR_kid _ _ kidW_kid (orR_kid _ _ (kidAny_kid _ all_sound2) (orR_kid _ _ (shortRear_kid _ _ rear_all short_root) (lateAny_kid _ all_sound2)))). Qed.
Theorem kidW2_reg : regSoundF kidW2. Proof. exact (orR_reg _ _ kidW_reg (orR_reg _ _ (kidAny_reg _) (orR_reg _ _ (shortAny_reg _ _) (lateAny_reg _)))). Qed.
Theorem kidW_in n0 z t : kidW n0 z t=true -> kidW2 n0 z t=true. Proof. exact (orR_new _ _ n0 z t). Qed.
Theorem late_in n0 z t : lateAny allS2 n0 z t=true -> kidW2 n0 z t=true.
Proof. intro H. exact (orR_keep kidW _ n0 z t (orR_keep (kidAny allS2) _ n0 z t (orR_keep (shortAny rearAll lin3exk_levels.shortT) _ n0 z t H))). Qed.
End WidthS.
