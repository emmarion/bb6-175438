(* lin3yb7_date (stage lin3yb7): THE LAST LISTED ROW WITHOUT A SIZE.  k >= 9, the top dates (lin3yb1_date.topDatesL).
   lin3yb1_date.cut_index asked ~GAP_low_cut, because the listed rows wanted 8*k+400 <= Hf j.  The row laws now take the date premise lin3yb7_ready.dateOK, which every row has.
   tied_at k m j : row j has its date at its deadline.   last_untied : an index c with every row above it tied; c = 0 or row c+1 is not tied.
   ties_from  : ANY c <= M-2 with every row above it tied gives lin3ex6u_y01h_orbit.rowTies: tied rows above the last untied one may be listed too.
   cut_above  : the index one above the last untied row: the tied row above a carrying one is listed.
   cut_free   : the index for the stack theorems, no premise on the dates.   No level by itself, no step bound. *)
From L3 Require lin3ex6u_y01h_orbit lin3ex6u_y01h_rows lin3e565_seed lin3e565_tail lin3xw3_top.
From Coq Require Import Arith Lia.
From L3 Require Import lin3yb1_date.
Local Open Scope nat_scope.
Local Notation dt := lin3ex6u_y01h_rows.dt.
Local Notation rowTies := lin3ex6u_y01h_orbit.rowTies.
Definition tied_at (k m j:nat) : Prop := lU k m j=lM k m j.
Section Cut.
Variables (k m:nat).
Local Notation U := (lU k m).
Local Notation D := (lM k m).
Local Notation M := (k-6).
Local Notation hf := (hf k m).
Local Notation sf := (sf k m).
Hypothesis K : 9<=k.
Hypothesis Tp : topDatesL k m.
Theorem ties_from c : c<=M-2 -> (forall j,c<j<=M -> tied_at k m (S j)) -> rowTies M c hf sf.
Proof.
 intros C T0. assert (Tie:forall j,c<=j<M -> hf j=dt hf sf (S j)).
 { intros j J. rewrite (row_date k m K Tp (S j) ltac:(lia)). symmetry. exact (T0 (S j) ltac:(lia)). }
 split;[exact Tie|]. split;[exact (top_index k m K Tp)|].
 pose proof Tp as (E7 & _ & E6 & _). assert (H2:hf (M-2)=207) by (unfold lin3yb1_date.hf;replace (S (M-2)) with (k-7) by lia;rewrite E7;reflexivity).
 assert (G:forall e,c+(e+2)<=M -> 13*4^(e+2)-3<hf (M-(e+2))).
 { induction e as [|e IHe];intro E1;[change (0+2) with 2;rewrite H2;change (13*4^2-3) with 205;lia|].
   specialize (IHe ltac:(lia)). pose proof (Tie (M-(S e+2)) ltac:(lia)) as X. replace (S (M-(S e+2))) with (M-(e+2)) in X by lia.
   unfold lin3ex6u_y01h_rows.dt,lin3e565_seed.thirdDate in X. rewrite X. change (S e+2) with (S (e+2)). rewrite Nat.pow_succ_r'. generalize dependent (4^(e+2)). intros. lia. }
 specialize (G (M-c-2) ltac:(lia)). replace (M-c-2+2) with (M-c) in G by lia. replace (M-(M-c)) with c in G by lia. exact G.
Qed.
Theorem last_untied a : a<=M -> exists c,c<=a /\ (c=0 \/ ~tied_at k m (S c)) /\ forall j,c<j<=a -> tied_at k m (S j).
Proof.
 induction a as [|a IH];intro A.
 - exists 0. split;[lia|]. split;[left;reflexivity|]. intros. lia.
 - destruct (Nat.eq_dec (U (S (S a))) (D (S (S a)))) as [B|B].
   + destruct (IH ltac:(lia)) as (c & C1 & C2 & C3). exists c. split;[lia|]. split;[exact C2|]. intros j J. destruct (Nat.eq_dec j (S a)) as [->|N];[exact B|apply C3;lia].
   + exists (S a). split;[lia|]. split;[right;exact B|]. intros. lia.
Qed.
Theorem cut_free : exists c,c<=M-2 /\ (c=0 \/ ~tied_at k m (S c)) /\ (forall j,c<j<=M -> tied_at k m (S j)) /\ rowTies M c hf sf.
Proof.
 destruct (last_untied M (le_n _)) as (c & C1 & C2 & C3).
 assert (C:c<=M-2).
 { destruct C2 as [->|C2];[lia|]. pose proof Tp as (E7 & M7 & E6 & M6 & E5 & M5). unfold tied_at in C2.
   destruct (Nat.eq_dec c M) as [->|N1];[exfalso;apply C2;replace (S M) with (k-5) by lia;congruence|].
   destruct (Nat.eq_dec c (M-1)) as [->|N2];[exfalso;apply C2;replace (S (M-1)) with (k-6) by lia;congruence|]. lia. }
 exists c. split;[exact C|]. split;[exact C2|]. split;[exact C3|]. exact (ties_from c C C3).
Qed.
Theorem cut_index_free : exists c,c<M /\ rowTies M c hf sf.
Proof. destruct cut_free as (c & C & _ & _ & T). exists c. split;[lia|exact T]. Qed.
(* the same, one row higher: every row from c+1 up is tied, so the row above any untied row is listed *)
Theorem cut_above : exists c,c<M /\ (forall j,c<=j<=M -> tied_at k m (S j)) /\ rowTies M c hf sf.
Proof.
 destruct cut_free as (c & C1 & C2 & C3 & _). pose proof Tp as (E7 & M7 & E6 & M6 & E5 & M5).
 assert (C:c<=M-3).
 { destruct (Nat.eq_dec c (M-2)) as [->|N];[|lia]. destruct C2 as [C2|C2];[lia|]. exfalso. apply C2. unfold tied_at. replace (S (M-2)) with (k-7) by lia. congruence. }
 exists (S c). split;[lia|]. split;[intros j J;apply C3;lia|]. apply ties_from;[lia|]. intros j J. apply C3. lia.
Qed.
End Cut.
