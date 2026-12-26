From BusyCoq Require BB62 TM.
From L3 Require lin3xp1_stop lin3v16_modes lin3xo1_reg lin3w02_s16gen lin3w13_rootg lin3e787_stop lin3e699_guard lin3e699_pin lin3e83_law lin3xg0_reg lin3i22_rear lin3v05_end lin3x32_frame.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e83_law lin3w48_fast lin3y03_num lin3y03_level lin3xh0_reg.
Local Open Scope nat_scope.
From L3 Require lin3xp1_reg lin3xu5_stop lin3xu5_kid lin3xs4_stop lin3xs4_kid lin3xs9_kid lin3xs9_part.
(* lin3xu5_num: THE THIN BRANCH AND THE NUMBER TESTS (they mention the old base: sizeT, rootT, rowR, the 1024-bit tests).
   Regular: oneBothR = CrossOne up to the mode edge R <= 5 on PINCH AND FOLD, both parities of the turns; stop test lin3xp1_reg.oneAnyT (5 y < 8 X, X <= 5 y; X = 2^pK, y = measured k Q), the stop label gS r is ignored; roots and rows as lin3xg0_reg.rowR takes them.  oneBothOver old: the combinator over ANY sound checker; it contains lin3xp1_reg.oneAnyR (one_both_286).
   Child: kid_one_parts = the three kinds of root for one stop, from the same number test (free, occupied, First).
   n0 = level - 5, z = level - 7. *)
Definition routeT (k:nat) : bool := (Nat.eqb (k mod 4) 2 || Nat.eqb (k mod 4) 3)%bool.
Lemma route_ok k : routeT k=true -> k mod 4=2 \/ k mod 4=3.
Proof. unfold routeT. intro H. apply Bool.orb_true_iff in H. destruct H as [H|H];apply Nat.eqb_eq in H;auto. Qed.
Definition oneBothR (n0 z:nat) (r:RegLevel) : bool := let k:=level (S n0) in
 routeT k &&& sizeT k z r &&& lin3xp1_reg.oneAnyT k (gQ r) &&& rootT k (gR r) (gC r) &&& lin3xg0_reg.rowR k z r.
Local Notation entry n0 z := (lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z)).
Theorem one_both_level n0 z r (src:Q*tape) : c0 -[tm]->+ src -> entry n0 z src -> oneBothR n0 z r=true ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n0) (S z) false (lin3v05_end.Wk (S (S n0)) (S z)) dst.
Proof.
 intros Start Nx H. unfold oneBothR in H. cbv zeta in H. apply both in H. destruct H as (H & Rw). apply both in H. destruct H as (H & Ro). apply both in H. destruct H as (H & St).
 apply both in H. destruct H as (Mk & Sz).
 pose proof Sz as Sz'. unfold sizeT in Sz'. do 7 (apply both in Sz';let A:=fresh "A" in destruct Sz' as (Sz' & A)). apply Nat.eqb_eq in Sz'. apply Nat.leb_le in A5.
 assert (K:7<=level (S n0)) by (clear - Sz';lia). destruct (lin3xp1_reg.one_any_ok _ _ K St) as (VQ & Tw).
 destruct (root_ok _ _ _ K Ro) as (_ & P & _).
 refine (lin3xg0_reg.step_of_stop n0 z r src Start Nx Sz Ro Rw VQ _).
 destruct (lin3xu5_stop.one_whole_pass n0 z Sz' A5 P (route_ok _ Mk) Tw) as (M & fr & qe & h & Pa & Sp).
 exists M,fr,qe,h. split;[exact (proj1 (lin3xs4_stop.one_both _ _ _ _ Pa))|exact Sp].
Qed.
Definition oneBothOver (old:nat->nat->anyLevel->bool) (n0 z:nat) (t:anyLevel) : bool :=
 match t with Reg r => if oneBothR n0 z r then true else old n0 z t | _ => old n0 z t end.
Lemma one_both_route n0 z r : oneBothR n0 z r=true -> level (S n0) mod 4<>0.
Proof. intros H E. unfold oneBothR in H. cbv zeta in H. do 4 (apply both in H;destruct H as (H & _)). destruct (route_ok _ H) as [X|X];rewrite E in X;discriminate X. Qed.
Theorem one_both_over_level old : lin3xp1_reg.regSound old -> lin3xp1_reg.regSound (oneBothOver old).
Proof.
 intros Old n0 z t src Start Nx H M. unfold oneBothOver in H. destruct t as [r|r|r];try exact (Old _ _ _ src Start Nx H M).
 destruct (oneBothR n0 z r) eqn:E;[exact (one_both_level n0 z r src Start Nx E)|exact (Old _ _ _ src Start Nx H M)].
Qed.
Theorem one_both_over_line old : lin3xp1_reg.kidSound old -> lin3xp1_reg.kidSound (oneBothOver old).
Proof.
 intros Old n0 z t src Start Nx H M. unfold oneBothOver in H. destruct t as [r|r|r];try exact (Old _ _ _ src Start Nx H M).
 destruct (oneBothR n0 z r) eqn:E;[destruct (one_both_route n0 z r E M)|exact (Old _ _ _ src Start Nx H M)].
Qed.
Theorem one_both_over_keep old n0 z t : old n0 z t=true -> oneBothOver old n0 z t=true.
Proof. intro H. unfold oneBothOver. destruct t as [r|r|r];try exact H. destruct (oneBothR n0 z r);[reflexivity|exact H]. Qed.
Theorem one_both_over_new old n0 z r : oneBothR n0 z r=true -> oneBothOver old n0 z (Reg r)=true.
Proof. intro H. unfold oneBothOver. rewrite H. reflexivity. Qed.
(* the branch of 286 (pinch, even turns) is inside *)
Theorem one_both_286 n0 z r : lin3xp1_reg.oneAnyR n0 z r=true -> oneBothR n0 z r=true.
Proof.
 intro H. pose proof (lin3xp1_reg.one_route n0 z r H) as M. unfold lin3xp1_reg.oneAnyR in H. cbv zeta in H. do 4 (apply both in H;let A:=fresh "A" in destruct H as (H & A)).
 unfold oneBothR. cbv zeta. unfold routeT. rewrite M,A2,A1,A0,A. reflexivity.
Qed.
(* THE CHILD: one stop, three kinds of root *)
Theorem kid_one_parts n z Q : let k:=level n in let q:=lin3e699_guard.lastTurn k in let hh:=18+4*q in let cb:=lin3e35_kap.PK k+4 in
 k=z+7 -> k mod 4=0 -> (64<=lin3e83_law.pK k)%Z -> lin3xp1_reg.oneAnyT k Q=true -> Z.of_nat q=Q /\
 (lin3e696_law.rootCase k (lin3e671_law.rootDate k) -> lin3f18_sweep.seedGap k -> lin3xs4_kid.KidStop n hh cb) /\
 (lin3e671_law.rootDate k mod 2=1 -> (lin3x05_guard.contact k<=lin3e9_unit.AP (lin3e41_tow.dP (lin3e257_measured.lowD k 3)))%Z -> lin3x05_child.occGap k -> lin3xs4_kid.KidStopO n hh cb) /\
 (lin3e695_law.rootFirst k (lin3e671_law.rootDate k) -> lin3xs9_kid.StopAny n hh cb).
Proof.
 intros k q hh cb Ek K4 Pk T. assert (K:7<=k) by (clear - Ek;lia). destruct (lin3xp1_reg.one_any_ok k Q K T) as (V & St).
 split;[exact V|]. split;[exact (lin3xu5_kid.kid_one n z Ek K4 Pk St)|]. split;[exact (lin3xu5_kid.kid_one_occ n z Ek K4 Pk St)|].
 intro Fi. destruct (lin3xu5_kid.kid_one_first n z Ek K4 Pk St Fi) as (Law & Stop).
 split;[exact (lin3xs4_kid.sizes_of n lin3y03_num.One K)|]. eexists. split;[exact Law|exact (lin3xs9_part.stop_of_T n _ _ _ Stop)].
Qed.
