(* lin3ya0_cond: THE CONDITIONAL THEOREM over the one base checker (stage lin3ya0; by hand).  Proves no level, moves no step bound.
   coverW k: SOME table of level k is accepted at SOME number width.  No level cap anywhere.  Every level counts by itself: a child and its line need not be paired, their seam is the original lineEntry. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Arith List ZArith Lia.
From L3 Require lin3exr_cond lin3xs3_reg lin3xm9_wide lin3ya0_old lin3v05_end lin3i22_rear.
From L3 Require Import lin3r_rules lin3e221_loop lin3ex1_levels lin3ya0_free.
Local Open Scope nat_scope.
Definition coverW (k:nat) : Prop := if Nat.eqb (k mod 4) 1 then exists w t,@freeL (W w) (k-4) t=true else exists w t,@freeR (W w) (k-5) (k-7) t=true.
Lemma level_of j : level (S (4+j))=9+j. Proof. unfold level. lia. Qed.
Theorem cover_step k : 9<=k -> coverW k -> stepAt k.
Proof.
 intros K C. destruct (shift k K) as (j & E). subst k. unfold coverW in C. unfold stepAt. destruct ((9+j) mod 4) as [|[|m]] eqn:M;cbn [Nat.eqb] in C;destruct C as (w & t & T).
 - intros c (Start & En). exact (@freeR_kid (W w) (4+j) (2+j) t c Start En T (eq_trans (f_equal (fun x=>x mod 4) (level_of j)) M)).
 - intros c d Start Run En. destruct (@freeL_line (W w) (5+j) t c d Start Run En T) as (dst & R & N).
   exists dst. split;[exact R|]. split;[exact (progress_trans _ _ _ _ Start R)|exact N].
 - intros c (Start & En). destruct (@freeR_reg (W w) (4+j) (2+j) t c Start En T ltac:(rewrite level_of,M;discriminate)) as (dst & R & N).
   exists dst. split;[exact R|]. split;[exact (progress_trans _ _ _ _ Start R)|exact N].
Qed.
(* a table the old checkers accept counts, whatever its level *)
Theorem cover_oldR k t : k mod 4<>1 -> lin3xs3_reg.allR9 (k-5) (k-7) t=true -> coverW k.
Proof. intros M H. unfold coverW. destruct (Nat.eqb_spec (k mod 4) 1) as [E|_];[exfalso;exact (M E)|]. exists 1024%Z,t. exact (lin3ya0_old.incl_allR9 _ _ _ H). Qed.
Theorem cover_oldL k t : k mod 4=1 -> lin3xm9_wide.allL4 (k-4) t=true -> coverW k.
Proof. intros M H. unfold coverW. rewrite M. exists 1024%Z,t. exact (lin3ya0_old.incl_allL4 _ _ H). Qed.
(* from any level the machine is known to enter; a level without a table may bring its own step theorem *)
Theorem never_halts_after k0 c : 9<=k0 -> k0 mod 4<>1 -> regular k0 c -> (forall k,k0<=k -> coverW k \/ stepAt k) -> ~halts tm c0.
Proof.
 intros K9 M0 R H. assert (St:forall k,k0<=k -> stepAt k).
 { intros k L. destruct (H k L) as [C|S0];[exact (cover_step k (Nat.le_trans _ _ _ K9 L) C)|exact S0]. }
 apply (lin3exr_cond.jump_from k0 c M0 R). intros k L M.
 apply lin3exr_cond.step_jump;[clear - L K9;lia|exact M|exact (St k L)|exact (St (S k) (Nat.le_trans _ _ _ L (Nat.le_succ_diag_r k)))].
Qed.
Theorem never_halts_mixed : (forall k,287<=k -> coverW k \/ stepAt k) -> ~halts tm c0.
Proof. destruct lin3exr_cond.entry287 as (c & R). exact (never_halts_after 287 c (proj1 (Nat.leb_le 9 287) eq_refl) ltac:(discriminate) R). Qed.
Theorem never_halts_free : (forall k,287<=k -> coverW k) -> ~halts tm c0.
Proof. intro H. apply never_halts_mixed. intros k L. left. exact (H k L). Qed.
