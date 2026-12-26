(* lin3ya1_cond (stage lin3ya1, by hand): THE CONDITIONAL THEOREM, ONCE, over ANY sound pair of checkers.  Proves no level, moves no step bound.
   A checker family gives for every number width a boolean on tables; soundR / soundL are the three soundness statements of the base (lin3ya0_free), at every width.
   coverP R L k: some table of level k is accepted at some width.  Tables of different levels may use different widths; a child and its line are not paired.
   A new law changes the list R or L and nothing here.  halt_in_gap: if every level from 287 on is covered or lies in GAP, a halt gives an actual level >= 287 in GAP. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Arith List ZArith Lia.
From L3 Require lin3exr_cond lin3ya0_cond lin3x32_frame.
From L3 Require Import lin3r_rules lin3e221_loop lin3ex1_levels lin3xh0_reg lin3xh0_line lin3ya0_free.
Local Open Scope nat_scope.
Definition checkerR : Type := Width->nat->nat->lin3xh0_reg.anyLevel->bool.
Definition checkerL : Type := Width->nat->lin3xh0_line.anyLine->bool.
Definition soundR (R:checkerR) : Prop := forall w,regSoundF (R w) /\ kidSoundF (R w).
Definition soundL (L:checkerL) : Prop := forall w,lineSoundF (L w).
Definition coverP (R:checkerR) (L:checkerL) (k:nat) : Prop := if Nat.eqb (k mod 4) 1 then exists w t,L (W w) (k-4) t=true else exists w t,R (W w) (k-5) (k-7) t=true.
(* the level step at each route, over the entries of the base: what any part theorem has to give *)
Definition regStep (n0 z:nat) : Prop := forall src:Q*tape,c0 -[tm]->+ src -> entryF n0 z src -> exists dst,src -[tm]->+ dst /\ entryF (S n0) (S z) dst.
Definition kidStep (n0 z:nat) : Prop := forall src:Q*tape,c0 -[tm]->+ src -> entryF n0 z src -> exists dst,src -[tm]->+ dst /\ lin3x32_frame.lineEntry (S n0) z dst.
Definition lineStep (N:nat) : Prop := forall src dst0:Q*tape,c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lin3x32_frame.lineEntry (N-1) (N-4) dst0 -> exists dst,src -[tm]->+ dst /\ entryF N (N-2) dst.
Theorem reg_stepAt k : 9<=k -> k mod 4=2 \/ k mod 4=3 -> regStep (k-5) (k-7) -> stepAt k.
Proof.
 intros K M H. destruct (shift k K) as (j & E). subst k. unfold stepAt. destruct M as [M|M];rewrite M;intros c (Start & En);
 destruct (H c Start En) as (dst & R & N);exists dst;(split;[exact R|]);(split;[exact (progress_trans _ _ _ _ Start R)|exact N]).
Qed.
Theorem kid_stepAt k : 9<=k -> k mod 4=0 -> kidStep (k-5) (k-7) -> stepAt k.
Proof. intros K M H. destruct (shift k K) as (j & E). subst k. unfold stepAt. rewrite M. intros c (Start & En). exact (H c Start En). Qed.
Theorem line_stepAt k : 9<=k -> k mod 4=1 -> lineStep (k-4) -> stepAt k.
Proof.
 intros K M H. destruct (shift k K) as (j & E). subst k. unfold stepAt. rewrite M. intros c d Start Run En.
 destruct (H c d Start Run En) as (dst & R & N). exists dst. split;[exact R|]. split;[exact (progress_trans _ _ _ _ Start R)|exact N].
Qed.
Theorem cover_step R L : soundR R -> soundL L -> forall k,9<=k -> coverP R L k -> stepAt k.
Proof.
 intros SR SL k K C. unfold coverP in C. destruct (Nat.eqb_spec (k mod 4) 1) as [M|M].
 - destruct C as (w & t & T). apply (line_stepAt k K M). intros src dst0 St Run En. exact (SL (W w) (k-4) t src dst0 St Run En T).
 - destruct C as (w & t & T). assert (E:level (S (k-5))=k) by (unfold level;clear - K;lia). destruct (Nat.eq_dec (k mod 4) 0) as [Z|Z].
   + apply (kid_stepAt k K Z). intros src St En. exact (proj2 (SR (W w)) (k-5) (k-7) t src St En T (eq_trans (f_equal (fun x=>x mod 4) E) Z)).
   + apply (reg_stepAt k K). { pose proof (Nat.mod_upper_bound k 4 ltac:(discriminate)) as B. clear - B M Z. lia. }
     intros src St En. exact (proj1 (SR (W w)) (k-5) (k-7) t src St En T ltac:(rewrite E;exact Z)).
Qed.
(* THE CONDITIONAL THEOREM *)
Theorem never_halts_if R L : soundR R -> soundL L -> (forall k,287<=k -> coverP R L k \/ stepAt k) -> ~halts tm c0.
Proof.
 intros SR SL H. apply lin3ya0_cond.never_halts_mixed. intros k K. right. destruct (H k K) as [C|C];[|exact C].
 exact (cover_step R L SR SL k (Nat.le_trans _ _ _ (proj1 (Nat.leb_le 9 287) eq_refl) K) C).
Qed.
(* THE SAME AS A REDUCTION: a halt points to an actual level in the gap (constructive: a halt happens after finitely many steps, so finitely many levels are looked at) *)
Lemma halt_after a b N : halts_in tm a N -> a -[tm]->+ b -> exists M,M<N /\ halts_in tm b M.
Proof. intros H R. apply progress_multistep in R. destruct R as (n & R). pose proof (within_halt _ _ _ _ _ H R) as L. exists (N-S n). split;[lia|exact (preceeds_halt _ _ _ _ _ H R L)]. Qed.
Theorem gap_from (GAP:nat->Prop) k0 c : 9<=k0 -> k0 mod 4<>1 -> regular k0 c -> (forall k,k0<=k -> stepAt k \/ GAP k) -> halts tm c0 -> exists k,k0<=k /\ GAP k.
Proof.
 intros K9 M0 R H (N0 & Hl). destruct (halt_after _ _ _ Hl (proj1 R)) as (N & _ & HN). clear Hl N0.
 assert (G:forall N a k,k0<=k -> k mod 4<>1 -> regular k a -> halts_in tm a N -> exists k,k0<=k /\ GAP k).
 { clear N c R HN. induction N as [N IH] using lt_wf_ind. intros a k L M Ra Ha.
   destruct (H k L) as [S1|S1];[|exists k;exact (conj L S1)]. destruct (H (S k) (Nat.le_trans _ _ _ L (Nat.le_succ_diag_r k))) as [S2|S2];[|exists (S k);split;[lia|exact S2]].
   destruct (past k a (Nat.le_trans _ _ _ K9 L) M S1 S2 Ra) as (k' & b & D & M' & Run & Rb). destruct (halt_after _ _ _ Ha Run) as (N' & Lt & Hb).
   exact (IH N' Lt b k' ltac:(clear - D L;lia) M' Rb Hb). }
 exact (G N c k0 (le_n _) M0 R HN).
Qed.
Theorem halt_in_gap (GAP:nat->Prop) R L : soundR R -> soundL L -> (forall k,287<=k -> coverP R L k \/ stepAt k \/ GAP k) -> halts tm c0 -> exists k,287<=k /\ GAP k.
Proof.
 intros SR SL H. destruct lin3exr_cond.entry287 as (c & Rg). apply (gap_from GAP 287 c (proj1 (Nat.leb_le 9 287) eq_refl) ltac:(discriminate) Rg).
 intros k K. destruct (H k K) as [C|[C|C]];[left|left;exact C|right;exact C]. exact (cover_step R L SR SL k (Nat.le_trans _ _ _ (proj1 (Nat.leb_le 9 287) eq_refl) K) C).
Qed.
Corollary never_halts_unless (GAP:nat->Prop) R L : soundR R -> soundL L -> (forall k,287<=k -> coverP R L k \/ stepAt k \/ GAP k) -> (forall k,287<=k -> ~GAP k) -> ~halts tm c0.
Proof. intros SR SL H N Hl. destruct (halt_in_gap GAP R L SR SL H Hl) as (k & K & G). exact (N k K G). Qed.
(* one more branch *)
Theorem sound_orR A B : soundR A -> soundR B -> soundR (fun w=>orR (A w) (B w)).
Proof. intros HA HB w. split;[exact (orR_reg _ _ (proj1 (HA w)) (proj1 (HB w)))|exact (orR_kid _ _ (proj2 (HA w)) (proj2 (HB w)))]. Qed.
Theorem sound_orL A B : soundL A -> soundL B -> soundL (fun w=>orL (A w) (B w)).
Proof. intros HA HB w. exact (orL_line _ _ (HA w) (HB w)). Qed.
Theorem cover_more (R R':checkerR) (L L':checkerL) k : (forall w n0 z t,R w n0 z t=true -> R' w n0 z t=true) -> (forall w N t,L w N t=true -> L' w N t=true) -> coverP R L k -> coverP R' L' k.
Proof. intros A B H. unfold coverP in *. destruct (Nat.eqb (k mod 4) 1);destruct H as (w & t & T);exists w,t;[exact (B _ _ _ T)|exact (A _ _ _ _ T)]. Qed.
(* the base is an instance *)
Definition baseR : checkerR := @freeR.
Definition baseL : checkerL := @freeL.
Theorem base_soundR : soundR baseR. Proof. intro w. exact (conj (@freeR_reg w) (@freeR_kid w)). Qed.
Theorem base_soundL : soundL baseL. Proof. intro w. exact (@freeL_line w). Qed.
