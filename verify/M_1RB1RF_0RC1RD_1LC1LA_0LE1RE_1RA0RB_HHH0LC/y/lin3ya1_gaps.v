(* lin3ya1_gaps (stage lin3ya1, by hand): THE FINAL CONDITIONAL THEOREM FED BY COVER THEOREMS.  "L3 does not halt unless some level falls into a named gap."
   Every coordinate brings a statement `covered \/ GAP k`; the stop of pinch and fold is brought here (lin3xv1's stop cover over the base: five explicit gaps).  The other gaps are variables.  Tables count too: a level accepted by any sound checker pair is covered.
   Proves no level, no step bound; does not say that a gap is empty. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Arith List ZArith Lia.
From L3 Require lin3xv1_cover lin3ya8_z_xv1_cover lin3xv1_date lin3xv1_margin lin3exf_size lin3e83_law lin3e699_guard lin3e671_law lin3x05_shape lin3xu1_kid.
From L3 Require Import lin3r_rules lin3e221_loop lin3ex1_levels lin3ya0_free lin3ya1_cond lin3ya1_parts lin3ya1_tests.
From L3 Require lin3xs4_reg lin3ya3_z_xu1_four lin3ya3_line.
Local Open Scope nat_scope.
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Notation rootDate := lin3e671_law.rootDate.
(* the five gaps of the stop on pinch and fold, exact integer inequalities in k (lin3xv1_cover) *)
Definition stopGap (k:nat) : Prop := lin3xv1_cover.GAP_two k \/ lin3xv1_cover.GAP_four k \/ lin3xv1_cover.GAP_merge_four k \/ lin3xv1_cover.GAP_merge_four_odd k \/ lin3xv1_cover.GAP_rest (k-4).
Lemma scale64 k : 7<=k -> (64<=lin3e83_law.pK k)%Z. Proof. intro K. refine (Z.le_trans _ _ _ _ (lin3exf_size.p_big k K)). lia. Qed.
Theorem stop_at n0 z : level (S n0)=z+7 -> 1<=z -> level (S n0) mod 4=2 \/ level (S n0) mod 4=3 -> lin3ya8_z_xv1_cover.StopAt (S n0) z \/ stopGap (level (S n0)).
Proof.
 intros Kz Z1 M. pose proof (lin3ya8_z_xv1_cover.stop_cover n0 z Kz Z1 (scale64 (level (S n0)) ltac:(clear - Kz;lia)) M) as H. cbv zeta in H. unfold stopGap. replace (level (S n0)-4) with (S n0) by (unfold level;clear;lia). tauto.
Qed.
Theorem stop_covered n0 z : level (S n0)=z+7 -> 1<=z -> level (S n0) mod 4=2 \/ level (S n0) mod 4=3 -> stopC n0 z \/ stopGap (level (S n0)).
Proof. intros Kz Z1 M. destruct (stop_at n0 z Kz Z1 M) as [[H|(_ & _ & H)]|G];[left;eexists;exact H|left;eexists;exact H|right;exact G]. Qed.
(* the level step off the five gaps, from root and row statements, or from root and row TESTS: no stop test, no cap on the level *)
Theorem cover_parts n0 z (GR GW:Prop) : level (S n0)=z+7 -> 1<=z -> level (S n0) mod 4=2 \/ level (S n0) mod 4=3 -> rootPlain n0 z \/ rootOdd1 n0 z \/ rootOdd3 n0 z \/ GR ->
 (rootPlain n0 z -> rowsPlain n0 z \/ GW) -> (rootOdd1 n0 z -> rowsOdd1 n0 z \/ GW) -> (rootOdd3 n0 z -> rowsOdd3 n0 z \/ GW) -> regStep n0 z \/ stopGap (level (S n0)) \/ GR \/ GW.
Proof.
 intros Kz Z1 M Ro W0 W1 W3. destruct (reg_cover n0 z _ GR GW (stop_covered n0 z Kz Z1 M) Ro W0 W1 W3) as [H|H];[left;exact (reg_parts_step n0 z Kz Z1 H)|right;exact H].
Qed.
Theorem cover_tests {w:Width} n0 z t : level (S n0) mod 4=2 \/ level (S n0) mod 4=3 -> ~stopGap (level (S n0)) -> numC (level (S n0)) z t=true -> lin3ya3_z_xu1_four.partsM n0 z false t=true -> regStep n0 z.
Proof.
 intros M Ng N Pt. destruct (num_facts _ _ _ N) as (Kz & Z1 & _). destruct (stop_covered n0 z Kz Z1 M) as [St|G];[|destruct (Ng G)].
 exact (reg_parts_step n0 z Kz Z1 (free_stop n0 z t N Pt St)).
Qed.
(* WHAT EACH ROUTE OWES, one cover per coordinate *)
Definition regOwes (GR GW:nat->Prop) (k:nat) : Prop := let n0:=k-5 in let z:=k-7 in (rootPlain n0 z \/ rootOdd1 n0 z \/ rootOdd3 n0 z \/ GR k) /\
 (rootPlain n0 z -> rowsPlain n0 z \/ GW k) /\ (rootOdd1 n0 z -> rowsOdd1 n0 z \/ GW k) /\ (rootOdd3 n0 z -> rowsOdd3 n0 z \/ GW k).
Definition kidOwes (P:kidStopT) (GK GH:nat->Prop) (k:nat) : Prop := ((exists hh cb,P (k-4) hh cb) \/ GK k) /\ (kidRest P (k-5) (k-7) \/ GH k).
Definition lineOwes (GL GT:nat->Prop) (k:nat) : Prop := let N:=k-4 in (lin3ya3_line.LineStop N 0 \/ lin3ya3_line.LineStop N 1 \/ GL k) /\
 (lin3ya3_line.LineStop N 0 -> lin3ya3_line.RestAt N 0 \/ GT k) /\ (lin3ya3_line.LineStop N 1 -> lin3ya3_line.RestAt N 1 \/ GT k).
Definition owes P GR GW GK GH GL GT (k:nat) : Prop := match k mod 4 with 0 => kidOwes P GK GH k | 1 => lineOwes GL GT k | _ => regOwes GR GW k end.
Definition someGap (GR GW GK GH GL GT:nat->Prop) (k:nat) : Prop := match k mod 4 with 0 => GK k \/ GH k | 1 => GL k \/ GT k | _ => stopGap k \/ GR k \/ GW k end.
Theorem owes_step P GR GW GK GH GL GT k : 9<=k -> owes P GR GW GK GH GL GT k -> stepAt k \/ someGap GR GW GK GH GL GT k.
Proof.
 intros K H. assert (E:level (S (k-5))=k) by (unfold level;clear - K;lia). assert (E4:S (k-5)=k-4) by (clear - K;lia).
 pose proof (kid_stepAt k K) as Sk. pose proof (line_stepAt k K) as Sl. pose proof (reg_stepAt k K) as Sr. pose proof (Nat.mod_upper_bound k 4 ltac:(discriminate)) as B.
 unfold owes,someGap in *. destruct (k mod 4) as [|[|m]] eqn:M.
 - destruct H as (A & C). destruct (kid_cover P (k-5) (k-7) (GK k) (GH k) ltac:(rewrite E4;exact A) C) as [S|G];[left;exact (Sk eq_refl S)|right;exact G].
 - destruct H as (A & C0 & C1). destruct (line_cover (k-4) (GL k) (GT k) A C0 C1) as [S|G];[left;exact (Sl eq_refl (line_parts_step _ S))|right;exact G].
 - assert (M':S (S m)=2 \/ S (S m)=3) by (clear - B;lia). destruct H as (A & W0 & W1 & W3).
   destruct (cover_parts (k-5) (k-7) (GR k) (GW k) ltac:(rewrite E;clear - K;lia) ltac:(clear - K;lia) ltac:(rewrite E,M;exact M') A W0 W1 W3) as [S|G];[left;exact (Sr M' S)|right;rewrite E in G;exact G].
Qed.
(* THE FINAL CONDITIONAL THEOREM: tables of any sound checker pair, step theorems, and covers with named gaps, level by level in any mixture.  A halt gives an actual level >= 287 in a named gap. *)
Theorem halt_only_in_gap R L P GR GW GK GH GL GT : soundR R -> soundL L ->
 (forall k,287<=k -> coverP R L k \/ stepAt k \/ owes P GR GW GK GH GL GT k) -> halts tm c0 -> exists k,287<=k /\ someGap GR GW GK GH GL GT k.
Proof.
 intros SR SL H. apply (halt_in_gap _ R L SR SL). intros k K. destruct (H k K) as [C|[C|C]];[left;exact C|right;left;exact C|right].
 exact (owes_step P GR GW GK GH GL GT k (Nat.le_trans _ _ _ (proj1 (Nat.leb_le 9 287) eq_refl) K) C).
Qed.
Corollary never_halts_unless_gap R L P GR GW GK GH GL GT : soundR R -> soundL L ->
 (forall k,287<=k -> coverP R L k \/ stepAt k \/ owes P GR GW GK GH GL GT k) -> (forall k,287<=k -> ~someGap GR GW GK GH GL GT k) -> ~halts tm c0.
Proof. intros SR SL H N Hl. destruct (halt_only_in_gap R L P GR GW GK GH GL GT SR SL H Hl) as (k & K & G). exact (N k K G). Qed.
