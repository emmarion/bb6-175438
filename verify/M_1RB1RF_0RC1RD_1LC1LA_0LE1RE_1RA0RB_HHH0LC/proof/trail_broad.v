(* Broad and lean gaps in a trail, and the words that a turn leaves of them. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require landing_residue margin_range register_jump register_residue register_state row_gaps size_costs size_level token_formula token_tests
 token_window train_left pair_turn.
From L3 Require Import frozen_word margin_law size_regular.
Import register_residue margin_range size_level size_costs size_regular token_formula token_window pair_turn token_tests register_state train_left
 frozen_word row_gaps margin_law landing_residue.
Local Open Scope Z_scope.
Definition mark k i j := Z.to_N (tokJ k i j-2).
Lemma large_scale k : (3<=k)%nat ->
 (N.to_nat 211<=P0K k)%nat /\ 256<=p4 (P0K k) <= p4 (PK k).
Proof.
 intro K. pose proof (p_big k K) as A. unfold pK in A.
 split;[lia|]. rewrite !p4_eq. change 256 with (4^4).
 split; apply Z.pow_le_mono_r;unfold PK;lia.
Qed.
Lemma last_gap k : (3<=k)%nat ->
 ranged (PK k) (L6K k) /\ rN (L6K k)=2%nat.
Proof.
 intro K. split;[|apply six_res]. unfold ranged. rewrite N2Z.inj_mul.
 change (Z.of_N 6) with 6. pose proof (large_scale k K) as (_ & A & B).
 pose proof (L_A (PK k)) as E. lia.
Qed.
Theorem mark_price k i j : (3<=k)%nat -> expOK i j -> 14<tokJ k i j -> ranged (PK k) (mark k i j).
Proof.
 intros K E T. pose proof (rem_low k i j K E) as U. unfold tokJ in *. rewrite (size_costs.KR_R _ (size_costs.regP k K)) in *.
 pose proof (L_A (PK k)) as D. unfold mark,ranged,tokJ. rewrite (size_costs.KR_R _ (size_costs.regP k K)),Z2N.id by lia. lia.
Qed.
Local Open Scope nat_scope.
Lemma six_bound p P : p<=S P ->
 ranged P (6*register_jump.LpN p).
Proof.
 intro H. unfold ranged. rewrite N2Z.inj_mul. change (Z.of_N 6) with 6%Z.
 pose proof (L_A p) as E.
 pose proof (register_size.fourS P) as F.
 assert (M:(1<=p4 p<=p4 (S P))%Z).
 { rewrite !p4_eq. split;[change 1%Z with (4^0)%Z|];apply Z.pow_le_mono_r;lia. }
 lia.
Qed.
Lemma markers gs r : trailR gs r = trainR (map N.to_nat gs) r.
Proof. induction gs; [reflexivity|]. cbn [trailR map trainR]. rewrite IHgs. reflexivity. Qed.
Local Open Scope Z_scope.
(* A price of at most A that uses the token up leaves a gap that can be read. *)
Theorem full_broad k i j :
 (3<=k)%nat -> expOK i j -> Yq k i j<=2^pK k -> tokJ k i j<=14 ->
 let g:=Z.to_N ((14-tokJ k i j)/3) in
 ranged (PK k) g /\ rN g=1%nat.
Proof.
 intros K E L T g.
 pose proof (proj1 (full_Y k K i j E) T) as U.
 pose proof (Price.full_room k i j K E L U) as R.
 unfold g,ranged,rN. split.
 - pose proof (A_big k K). rewrite token_window.width. lia.
 - apply Nat2Z.inj. rewrite N_nat_Z,N2Z.inj_mod,Z2N.id by (apply Z.div_pos;lia).
   exact (gap_m4b k i j K E).
Qed.
Theorem full_price k i j :
 (3<=k)%nat -> (2<=j)%nat -> expOK i (S j) ->
 capK k<=tokJ k i j -> tokJ k i (S j)<=14 ->
 let g:=Z.to_N ((14-tokJ k i (S j))/3) in
 ranged (PK k) g /\ rN g=1%nat.
Proof.
 intros K J E C. apply (full_broad k i (S j) K E). pose proof (proj1 (cross_Y k K i j ltac:(unfold expZ,expOK in *;lia)) C).
 pose proof (Yq_step k i j J E). pose proof (A_big k K). lia.
Qed.
(* What a head that lacks a part of the toll leaves of the gap g that pays for it. *)
Theorem lean_price k i j :
 (3<=k)%nat -> expOK i j ->
 14<tokJ k (i+2) j<capK k ->
 let g:=price_register.leanGap (PK k) (remT k (i+2) j) (mark k i j) in ranged (PK k) g /\ rN g=1%nat.
Proof.
 intros K E (L & U) g. unfold g,price_register.leanGap. pose proof (tok_div3 k (i+2) j) as D3. pose proof (KR_UKg (PK k)) as Ku.
 replace (price_register.tollL (PK k)-remT k (i+2) j) with ((tokJ k (i+2) j-14)/3) by (change (price_register.tollL (PK k)) with (UKg (PK k));lia). clear g D3 Ku.
 assert (D:15*Yq k (i+2) j<4*2^pK k).
 { destruct (Z_le_gt_dec (4*2^pK k) (15*Yq k (i+2) j));[|lia].
   pose proof (proj2 (full_Y k K (i+2) j ltac:(unfold expZ,expOK in *;lia)) l). lia. }
 rewrite (token_formula.Yq_shift k i j E) in D.
 pose proof (proj2 (band_Y k K i j E) ltac:(lia)) as Y.
 pose proof (proj2 (cross_Y k K i j E) ltac:(lia)) as X.
 destruct (mark_price k i j K E ltac:(pose proof (capK_big k K);lia)) as (_ & Hi).
 pose proof (gap_m4a k i j K E) as W.
 rewrite cap_A in U by exact K.
 pose proof (Price.half_width k) as B. pose proof (token_window.width k) as C. cbv zeta in C.
 pose proof (proj2 (large_scale k K)) as G.
 unfold mark,ranged,rN in *. cbv zeta.
 split.
 - rewrite Z2N.id by lia. lia.
 - apply Nat2Z.inj. rewrite N_nat_Z,N2Z.inj_mod,Z2N.id by lia.
   rewrite shift_m4,Z2N.id by lia. exact W.
Qed.
Local Open Scope nat_scope.
Lemma markers_paid k i n j u :
 3<=k -> 2<=j -> j+u<=n+2 -> expOK i (n+1) ->
 (capK k<=tokJ k i (n+1))%Z ->
 Forall (ranged (PK k)) (map (mark k i) (seq j u)).
Proof.
 intros K J B E C. apply Forall_forall. intros g H. apply in_map_iff in H as (t & <- & A).
 apply in_seq in A. unfold expOK in E.
 pose proof (tokJ_anti k i t (n+1) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
 apply (mark_price k i t K ltac:(unfold expOK;lia)). pose proof (capK_big k K). lia.
Qed.
