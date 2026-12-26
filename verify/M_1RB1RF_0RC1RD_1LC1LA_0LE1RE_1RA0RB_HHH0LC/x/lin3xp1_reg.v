From BusyCoq Require BB62 TM.
From L3 Require lin3xp1_stop lin3v16_modes lin3xo1_reg lin3w02_s16gen lin3w13_rootg lin3e787_stop lin3e699_guard lin3e699_pin lin3e83_law lin3xg0_reg lin3i22_rear lin3v05_end lin3x32_frame.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e83_law lin3w48_fast lin3y03_num lin3y03_level lin3xh0_reg.
Local Open Scope nat_scope.
(* lin3xp1_reg: THE PINCH'S CROSSONE UP TO THE MODE EDGE R <= 5, ANY TRAIL HEAD, as a checker branch, levels 6 mod 8 (even turns).  n0 = level - 5, z = level - 7; the level value is formed inside.
   Stop: 5 y < 8 X (the last turn) and X <= 5 y (R <= 5, the mode edge; it contains the old test R <= 15/4), X = 2^pK, y = measured k Q, R = X/y.
   The stop label gS r is IGNORED.  Roots and rows as lin3xg0_reg.rowR takes them.  No level cap of its own. *)
Definition oneAnyT (k:nat) (Q:Z) : bool := (1<=?Q)%Z &&& ltT k Q 5 8 &&& geT k Q 5 1.
Theorem one_any_ok k Q : 7<=k -> oneAnyT k Q=true -> Z.of_nat (lin3e699_guard.lastTurn k)=Q /\ lin3xp1_stop.oneAnyP k.
Proof.
 intros K H. unfold oneAnyT in H. apply both in H. destruct H as (H & B). apply both in H. destruct H as (Q1 & A). apply Z.leb_le in Q1.
 pose proof (meas_pos k Q) as P. pose proof (q_val Q Q1) as V. pose proof (q_succ Q Q1) as Sq.
 apply (lt_ok k Q K Q1) in A;[|discriminate|discriminate]. apply (ge_ok k Q K Q1) in B;[|discriminate|discriminate].
 set (q:=Z.to_nat Q) in *.
 assert (S0:lin3e787_stop.chooseStop k q=lin3e787_stop.CrossOne).
 { unfold lin3e787_stop.chooseStop. cbv zeta. rewrite (proj2 (Z.leb_le _ _)) by (clear - B;lia). reflexivity. }
 assert (E:lin3e699_guard.lastTurn k=q).
 { rewrite Sq in *. apply (lin3w02_s16gen.turn_band k (Z.to_nat (Q-1)) K);[clear - B P;lia|rewrite lin3w02_s16gen.lam2_num;clear - A;lia]. }
 split;[rewrite E;exact V|]. unfold lin3xp1_stop.oneAnyP. rewrite E. exact S0.
Qed.
(* the old test is inside *)
Theorem one_inside k Q : 7<=k -> stopT k One Q=true -> lin3xp1_stop.oneAnyP k.
Proof. intros K H. destruct (stop_ok k One Q K H) as (_ & S & _). exact S. Qed.
Definition mod8T (k:nat) : bool := Nat.eqb (k mod 8) 6.
Lemma mod8_ok k : mod8T k=true -> k mod 8=6 /\ k mod 4=2.
Proof.
 unfold mod8T. intro H. apply Nat.eqb_eq in H. split;[exact H|]. pose proof (Nat.div_mod_eq k 8) as D. rewrite H in D. rewrite D.
 replace (8*(k/8)+6) with (2+(2*(k/8)+1)*4) by (clear;lia). rewrite Nat.Div0.mod_add. reflexivity.
Qed.
Definition oneAnyR (n0 z:nat) (r:RegLevel) : bool := let k:=level (S n0) in
 mod8T k &&& sizeT k z r &&& oneAnyT k (gQ r) &&& rootT k (gR r) (gC r) &&& lin3xg0_reg.rowR k z r.
Local Notation entry n0 z := (lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z)).
Theorem one_any_level n0 z r (src:Q*tape) : c0 -[tm]->+ src -> entry n0 z src -> oneAnyR n0 z r=true ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n0) (S z) false (lin3v05_end.Wk (S (S n0)) (S z)) dst.
Proof.
 intros Start Nx H. unfold oneAnyR in H. cbv zeta in H. apply both in H. destruct H as (H & Rw). apply both in H. destruct H as (H & Ro). apply both in H. destruct H as (H & St).
 apply both in H. destruct H as (Mk & Sz).
 pose proof Sz as Sz'. unfold sizeT in Sz'. do 7 (apply both in Sz';let A:=fresh "A" in destruct Sz' as (Sz' & A)). apply Nat.eqb_eq in Sz'. apply Nat.leb_le in A5.
 assert (K:7<=level (S n0)) by (clear - Sz';lia). destruct (one_any_ok _ _ K St) as (VQ & Tw).
 destruct (root_ok _ _ _ K Ro) as (_ & P & _). destruct (mod8_ok _ Mk) as (M8 & M4).
 exact (lin3xg0_reg.step_of_stop n0 z r src Start Nx Sz Ro Rw VQ (lin3xp1_stop.one_any_stop n0 z Sz' A5 P M4 (lin3xp1_stop.turns_even (S n0) M8 K) Tw)).
Qed.
(* over ANY old checker of the merged table type *)
Definition oneAnyOver (old:nat->nat->anyLevel->bool) (n0 z:nat) (t:anyLevel) : bool :=
 match t with Reg r => if oneAnyR n0 z r then true else old n0 z t | _ => old n0 z t end.
Definition regSound (old:nat->nat->anyLevel->bool) : Prop := forall n0 z t (src:Q*tape),c0 -[tm]->+ src -> entry n0 z src -> old n0 z t=true -> level (S n0) mod 4<>0 ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n0) (S z) false (lin3v05_end.Wk (S (S n0)) (S z)) dst.
Definition kidSound (old:nat->nat->anyLevel->bool) : Prop := forall n0 z t (src:Q*tape),c0 -[tm]->+ src -> entry n0 z src -> old n0 z t=true -> level (S n0) mod 4=0 ->
 exists dst,src -[tm]->+ dst /\ lin3x32_frame.lineEntry (S n0) z dst.
Theorem one_over_level old : regSound old -> regSound (oneAnyOver old).
Proof.
 intros Old n0 z t src Start Nx H M. unfold oneAnyOver in H. destruct t as [r|r|r];try exact (Old _ _ _ src Start Nx H M).
 destruct (oneAnyR n0 z r) eqn:E;[exact (one_any_level n0 z r src Start Nx E)|exact (Old _ _ _ src Start Nx H M)].
Qed.
Lemma one_route n0 z r : oneAnyR n0 z r=true -> level (S n0) mod 4=2.
Proof. intro H. unfold oneAnyR in H. cbv zeta in H. do 4 (apply both in H;destruct H as (H & _)). exact (proj2 (mod8_ok _ H)). Qed.
Theorem one_over_line old : kidSound old -> kidSound (oneAnyOver old).
Proof.
 intros Old n0 z t src Start Nx H M. unfold oneAnyOver in H. destruct t as [r|r|r];try exact (Old _ _ _ src Start Nx H M).
 destruct (oneAnyR n0 z r) eqn:E;[pose proof (one_route n0 z r E) as E2;rewrite M in E2;discriminate E2|exact (Old _ _ _ src Start Nx H M)].
Qed.
Theorem one_over_keep old n0 z t : old n0 z t=true -> oneAnyOver old n0 z t=true.
Proof. intro H. unfold oneAnyOver. destruct t as [r|r|r];try exact H. destruct (oneAnyR n0 z r);[reflexivity|exact H]. Qed.
Theorem one_over_new old n0 z r : oneAnyR n0 z r=true -> oneAnyOver old n0 z (Reg r)=true.
Proof. intro H. unfold oneAnyOver. rewrite H. reflexivity. Qed.
(* over the widest checker, lin3xo1_reg.allR5 *)
Definition allO1 : nat->nat->anyLevel->bool := oneAnyOver lin3xo1_reg.allR5.
Theorem allO1_level : regSound allO1.
Proof. exact (one_over_level _ lin3xo1_reg.all_levelR5). Qed.
Theorem allO1_line : kidSound allO1.
Proof. exact (one_over_line _ lin3xo1_reg.all_lineR5). Qed.
Theorem allO1_keep n0 z t : lin3xo1_reg.allR5 n0 z t=true -> allO1 n0 z t=true.
Proof. exact (one_over_keep _ n0 z t). Qed.
