(* lin3exk_law (exploration): ONE ROOT-STEP LAW FOR THE OCCUPIED ROOT OFF THE LINE, any level n with 7 <= level n, any odd root date.
   With X = 4^P, x the root contact and A = 12P+16+4x (the sweep's contact number is 15A/X):
     15A <= 352X (outside the slip 112X < 15A, A < 8X+3P+12): the fee is spent and the rear is occBottom (merge at date 1 mod 4; merge and carry into row two at 3 mod 4, there up to x = 23/4 X);
     352X < 15A <= 472X: a shorter child, rear lin3exk_root.shortBottom, both residues, row two not visited.
   Conclusion form of lin3xe3_root.root_lean2 / lin3exi_root.root_leanU: rootAtB n B dst. *)
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e223_place lin3e525_tick lin3e573_order lin3e669_origin lin3e669_align lin3e668_law lin3e671_law lin3e257_measured lin3e259_index lin3e672_lean lin3e20_zone lin3e437_six lin3e554_source lin3e570_row lin3e786_switch lin3e786_fields lin3e774_residue lin3e767_cross lin3e772_index lin3e41_tow lin3xe3_root lin3exk_row.
From L3 Require lin3e504_hist lin3e548_cut lin3e773_lower lin3w43_root lin3w43_one lin3x05_guard lin3x05_one lin3x05_three lin3xe3_root lin3exi_root lin3exk_row lin3exk_root lin3exk_carry.
Unset Lia Cache.
Unset Nia Cache.
Local Open Scope Z_scope.
Local Opaque lin3e504_hist.due valueAt.
Local Notation contact := lin3x05_guard.contact.
Definition chargeR k : Z := chargeAt (upperP k) (contact k).
Definition spent k : Prop := 15*chargeR k<=112*scale (upperP k) \/ (8*scale (upperP k)+3*Z.of_nat (upperP k)+12<=chargeR k /\ 15*chargeR k<=352*scale (upperP k)).
Definition shorted k : Prop := 352*scale (upperP k)<15*chargeR k /\ 15*chargeR k<=472*scale (upperP k).
(* only for a merge at date 3 mod 4: the 23/4 route bound, and row two takes one more visit *)
Definition carries k U : Prop :=
 1024*scale (upperP k)*contact k+256*scale (upperP k)+8<=5888*(scale (upperP k)*scale (upperP k)) /\
 exists w T,walks (dP (secondD k)) (rowIn (secondD k) (initialUpper k) (S (finalCall (rootDate k)))) [] (secondOut k (rootDate k) U) w T /\
  runsZ (dP (secondD k)) w T=secondOut k (S (rootDate k)) U.
Definition occRear k U := if 352*scale (upperP k)<?15*chargeR k then lin3exk_root.shortBottom k U else lin3x05_one.occBottom k U.
Lemma spent_high k : (7<=k)%nat -> (rootDate k mod 2=1)%nat -> spent k -> lin3w43_root.highPrice k (rootDate k).
Proof.
 intros K Odd S0. pose proof (root_date k K) as F.
 split;[exact Odd|]. split;[exact (proj2 (lin3x05_three.root_digit k _ K F Odd))|exact S0].
Qed.
Lemma toll_carries k U : (7<=k)%nat -> (rootDate k mod 4=3)%nat -> secondToll k=true ->
 1024*scale (upperP k)*contact k+256*scale (upperP k)+8<=5888*(scale (upperP k)*scale (upperP k)) -> carries k U.
Proof.
 intros K M T B. split;[exact B|]. exact (lin3x05_three.second_again k _ U K (root_date k K) (lin3x05_one.root_large k K) M T).
Qed.
Theorem occ_root n U c : let k:=level n in
 (7<=k)%nat -> (rootDate k mod 2=1)%nat -> spent k \/ shorted k ->
 ((rootDate k mod 4=3)%nat -> spent k -> carries k U) -> atRoot n U c ->
 exists dst,c -[tm]->+ dst /\ lin3xe3_root.rootAtB n (occRear k U) dst.
Proof.
 intros k K Odd Bd Car At. unfold occRear. destruct (Z.ltb_spec (352*scale (upperP k)) (15*chargeR k)) as [H|H].
 - assert (S1:shorted k). { destruct Bd as [[L|[_ L]]|S1];[|lia|exact S1]. pose proof (scale_pos (upperP k)). lia. }
   exact (lin3exk_root.root_short n U c K Odd S1 At).
 - assert (S1:spent k) by (destruct Bd as [S1|[L _]];[exact S1|lia]).
   pose proof (spent_high k K Odd S1) as Pr.
   destruct (lin3exi_root.odd_four _ Odd) as [M|M].
   + exact (lin3w43_one.high_one n U c K M Pr At).
   + destruct (Car M S1) as [B Tw].
     exact (lin3exk_carry.occupied_three23 n U c K M (lin3exk_carry.high_merges k _ K (root_date k K) Pr) B Tw At).
Qed.
