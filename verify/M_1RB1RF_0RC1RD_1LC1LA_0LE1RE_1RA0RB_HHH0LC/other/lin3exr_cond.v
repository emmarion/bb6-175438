From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Arith List ZArith Lia.
From L3 Require Import lin3r_rules.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3ex1_levels lin3ex7_levels lin3ex7_all lin3xh0_reg lin3xh0_line lin3xm9_wide lin3xm8_reg lin3xq3_reg lin3xr3_reg lin3xr9_blank281 lin3xs0_blank286.
From L3 Require Import lin3e221_loop.
Local Open Scope nat_scope.
(* lin3exr_cond: THE CONDITIONAL THEOREM over the checkers of 2026-12-25 (stage lin3exr, exploration MAP).  Proves no level, moves no step bound.
   allR8 = lin3xq3_reg.kidZ (276) over lin3xr3_reg.allR7.  coverK k: some table of level k is accepted by tonight's widest checkers (fixed width).
   jumpAt k: what a level without a table still owes, in its weakest form: from the entry of level k the machine reaches the entry of SOME later level. *)
Import lin3ex1_levels.
Definition allR8 : nat->nat->lin3xh0_reg.anyLevel->bool := lin3xq3_reg.zeroOver lin3xr3_reg.allR7.
Theorem all_levelR8 n0 z t (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z) src -> allR8 n0 z t=true -> level (S n0) mod 4<>0 ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n0) (S z) false (lin3v05_end.Wk (S (S n0)) (S z)) dst.
Proof. exact (lin3xq3_reg.zero_over_level _ lin3xr3_reg.all_levelR7 n0 z t src). Qed.
Theorem all_lineR8 n0 z t (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z) src -> allR8 n0 z t=true -> level (S n0) mod 4=0 ->
 exists dst,src -[tm]->+ dst /\ lin3x32_frame.lineEntry (S n0) z dst.
Proof. exact (lin3xq3_reg.zero_over_line _ lin3xr3_reg.all_lineR7 n0 z t src). Qed.
Theorem keep_allR7 n0 z t : lin3xr3_reg.allR7 n0 z t=true -> allR8 n0 z t=true.
Proof. exact (lin3xq3_reg.zero_over_keep _ n0 z t). Qed.
Theorem keep_kidZ n0 z r : lin3xq3_reg.kidZ n0 z r=true -> allR8 n0 z (lin3xh0_reg.Reg r)=true.
Proof. exact (lin3xq3_reg.zero_over_new _ n0 z r). Qed.
Definition coverK (k:nat) : Prop := if Nat.eqb (k mod 4) 1 then exists t,lin3xm9_wide.allL4 (k-4) t=true else exists t,allR8 (k-5) (k-7) t=true.
Lemma level_of j : level (S (4+j))=9+j. Proof. unfold level. lia. Qed.
Theorem cover_step k : 9<=k -> coverK k -> stepAt k.
Proof.
 intros K C. destruct (shift k K) as (j & E). subst k. unfold coverK in C. unfold stepAt. destruct ((9+j) mod 4) as [|[|m]] eqn:M;cbn [Nat.eqb] in C;destruct C as (t & T).
 - intros c (Start & En). exact (all_lineR8 (4+j) (2+j) t c Start En T (eq_trans (f_equal (fun x=>x mod 4) (level_of j)) M)).
 - intros c d Start Run En. destruct (lin3xm9_wide.all_levelL4 (5+j) t c d Start Run En T) as (dst & R & N).
   exists dst. split;[exact R|]. split;[exact (progress_trans _ _ _ _ Start R)|exact N].
 - intros c (Start & En). destruct (all_levelR8 (4+j) (2+j) t c Start En T ltac:(rewrite level_of,M;discriminate)) as (dst & R & N).
   exists dst. split;[exact R|]. split;[exact (progress_trans _ _ _ _ Start R)|exact N].
Qed.
Definition jumpAt (k:nat) : Prop := forall c,regular k c -> exists k' c',k<k' /\ k' mod 4<>1 /\ c -[tm]->+ c' /\ regular k' c'.
Theorem step_jump k : 9<=k -> k mod 4<>1 -> stepAt k -> stepAt (S k) -> jumpAt k.
Proof.
 intros K M S1 S2 c R. destruct (past k c K M S1 S2 R) as (k' & c' & D & M' & Run & R'). exists k',c'. split;[clear - D;lia|]. exact (conj M' (conj Run R')).
Qed.
Theorem entry282 : exists c,regular 282 c.
Proof. destruct lin3xr9_blank281.twohundredeightyone_closed as (c & Start & Nx). exists c. exact (conj Start Nx). Qed.
Theorem entry287 : exists c,regular 287 c.
Proof. destruct lin3xs0_blank286.twohundredeightysix_closed as (c & Start & Nx). exists c. exact (conj Start Nx). Qed.
(* the induction in its weakest form, from any level the machine is known to enter *)
Theorem jump_from k0 c : k0 mod 4<>1 -> regular k0 c -> (forall k,k0<=k -> k mod 4<>1 -> jumpAt k) -> ~halts tm c0.
Proof.
 intros M0 R H. assert (N:~halts tm c).
 { apply (progress_nonhalt tm (fun a=>exists k,k0<=k /\ k mod 4<>1 /\ regular k a) c);[|exists k0;split;[apply le_n|split;[exact M0|exact R]]].
   intros a (k & L & M & Ra). destruct (H k L M a Ra) as (k' & b & D & M' & Run & Rb). exists b. split;[|exact Run]. exists k'. split;[clear - D L;lia|exact (conj M' Rb)]. }
 intro Hl. apply N. exact (proj1 (halts_evstep_iff _ _ _ (progress_evstep _ _ _ (proj1 R))) Hl).
Qed.
Definition owed (k:nat) : Prop := coverK k \/ lin3ex7_levels.levelOKw k \/ stepAt k.
(* THE REDUCTION: every level from k0 on has a table that tonight's checkers accept, or one that the older checkers accept at some finite width, or its own step theorem *)
Theorem never_halts_after k0 c : 9<=k0 -> k0 mod 4<>1 -> regular k0 c -> (forall k,k0<=k -> owed k) -> ~halts tm c0.
Proof.
 intros K9 M0 R H. assert (St:forall k,k0<=k -> stepAt k).
 { intros k L. destruct (H k L) as [C|[W|S0]];[exact (cover_step k (Nat.le_trans _ _ _ K9 L) C)|exact (lin3ex7_levels.tableW_step k W)|exact S0]. }
 apply (jump_from k0 c M0 R). intros k L M. apply step_jump;[clear - L K9;lia|exact M|exact (St k L)|exact (St (S k) (Nat.le_trans _ _ _ L (Nat.le_succ_diag_r k)))].
Qed.
Theorem never_halts_jump : (forall k,287<=k -> k mod 4<>1 -> jumpAt k) -> ~halts tm c0.
Proof. destruct entry287 as (c & R). exact (jump_from 287 c ltac:(discriminate) R). Qed.
Theorem never_halts_from282 : (forall k,282<=k -> owed k) -> ~halts tm c0.
Proof. destruct entry282 as (c & R). exact (never_halts_after 282 c (proj1 (Nat.leb_le 9 282) eq_refl) ltac:(discriminate) R). Qed.
Theorem never_halts_from287 : (forall k,287<=k -> owed k) -> ~halts tm c0.
Proof. destruct entry287 as (c & R). exact (never_halts_after 287 c (proj1 (Nat.leb_le 9 287) eq_refl) ltac:(discriminate) R). Qed.
(* the same, route by route: what each of the four families of levels owes *)
Theorem never_halts_routes :
 (forall k,287<=k -> k mod 4=0 -> (exists t,allR8 (k-5) (k-7) t=true) \/ forall c,regular k c -> exists d,c -[tm]->+ d /\ lin3x32_frame.lineEntry (k-4) (k-7) d) ->
 (forall k,287<=k -> k mod 4=1 -> (exists t,lin3xm9_wide.allL4 (k-4) t=true) \/ forall c d,c0 -[tm]->+ c -> c -[tm]->+ d -> lin3x32_frame.lineEntry (k-5) (k-8) d -> exists e,c -[tm]->+ e /\ regular (S k) e) ->
 (forall k,287<=k -> k mod 4=2 -> (exists t,allR8 (k-5) (k-7) t=true) \/ forall c,regular k c -> exists d,c -[tm]->+ d /\ regular (S k) d) ->
 (forall k,287<=k -> k mod 4=3 -> (exists t,allR8 (k-5) (k-7) t=true) \/ forall c,regular k c -> exists d,c -[tm]->+ d /\ regular (S k) d) ->
 ~halts tm c0.
Proof.
 intros H0 H1 H2 H3. apply never_halts_from287. intros k L. unfold owed,coverK,stepAt. pose proof (Nat.mod_upper_bound k 4 ltac:(discriminate)) as B.
 destruct (k mod 4) as [|[|[|[|m]]]] eqn:M;cbn [Nat.eqb].
 - destruct (H0 k L M) as [C|C];[left|right;right];exact C.
 - destruct (H1 k L M) as [C|C];[left|right;right];exact C.
 - destruct (H2 k L M) as [C|C];[left|right;right];exact C.
 - destruct (H3 k L M) as [C|C];[left|right;right];exact C.
 - exfalso. clear - B. lia.
Qed.
