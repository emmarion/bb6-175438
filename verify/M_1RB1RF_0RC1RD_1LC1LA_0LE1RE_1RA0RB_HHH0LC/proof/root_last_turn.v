(* The last turn and the first unpaid date of the root, and how far apart they are. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require level_number margin_range mass_growth pair_first pair_three price_register register_residue register_state root_date_index root_turn
 row_order row_price_level row_turns size_costs size_level token_formula trail_end visit_landing.
From L3 Require Import frozen_word root_amount row_ledger row_table row_visit token_balance visit_step.
Import row_table row_ledger row_turns row_order mass_growth visit_step size_costs visit_threshold root_amount root_turn size_level token_formula
 pair_first level_number pair_three root_date_index row_visit pair_place register_state price_register register_residue margin_range visit_landing
 List frozen_word.
Local Open Scope Z_scope.
Local Opaque lamT childWeight.
(* The price of starting a child fits into twelve parent visits.
   Allowing a marked factor on every second visit gives a factor of 3l. *)
Lemma child_start k i V :
 0<=V -> let l:=lamT i in
 childWeight (PL k (S i)) l V * row_scale k i <=
 (3*l)^12*V * row_scale k (S i).
Proof.
 intros B l. set (P:=PL k (S i)).
 change (factor P l*(muL l*(l^3*V))*(l*p4 P)<=
   (3*l)^12*V*(lamNext l*p4 (Pnx P))).
 pose proof (lamT_ge i) as L. fold l in L. rewrite token_balance.raised_power. pose proof (proj2 (factor_size P l ltac:(lia))) as F. set (x:=p4 P) in *.
 assert (X:0<=x) by (apply Z.lt_le_incl,register_size.four_pos). assert (H:2^20*l^2<=3^12*muL l^2) by (clear - L;unfold muL;nia). set (c:=l^14*V*x^4).
 assert (C:0<=c) by (apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg;[apply Z.pow_nonneg;clear - L;lia|exact B]|apply Z.pow_nonneg;exact X]).
 transitivity (2^16*c*(2^20*l^2)).
 - transitivity (2^34*x^3*l^11*(muL l*(l^3*V)*(l*x))).
   + rewrite <-Z.mul_assoc. apply Z.mul_le_mono_nonneg_r;[|exact F]. clear - L B X. repeat apply Z.mul_nonneg_nonneg;try apply Z.pow_nonneg;unfold muL;lia.
   + replace (2^16*c*(2^20*l^2)) with (2^34*c*l*(4*l)) by ring.
     replace (2^34*x^3*l^11*(muL l*(l^3*V)*(l*x))) with (2^34*c*l*muL l) by (unfold c;ring).
     clearbody c. clear - L C. apply Z.mul_le_mono_nonneg_l;[apply Z.mul_nonneg_nonneg|unfold muL];lia.
 - replace ((3*l)^12*V*(lamNext l*(65536*x^4))) with (2^16*c*(3^12*muL l^2)) by (unfold c,lamNext;ring).
   apply Z.mul_le_mono_nonneg_l;[lia|exact H].
Qed.
(* So an amount that pays a row up to the date 4h+12 leaves the next row enough up to h. *)
Lemma child_covers k i V h : covers k i V (4*h+12) -> covers k (S i) (childWeight (PL k (S i)) (lamT i) V) h.
Proof.
 intros [B H]. pose proof (lamT_ge i) as L. set (l:=lamT i) in *. split;[exact (child_positive _ l _ ltac:(lia) B)|].
 assert (Rate:0<=3*lamT (S i)<=(3*l)^4) by (change (lamT (S i)) with (lamNext l);clear - L;unfold lamNext,muL;nia).
 apply (proj2 (Z.mul_le_mono_pos_r _ _ _ (scale_pos k i))). rewrite <-Z.mul_assoc.
 eapply Z.le_trans;[apply Z.mul_le_mono_nonneg_l;[apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]|exact (child_start k i V ltac:(lia))]|].
 rewrite !Z.mul_assoc,(Z.mul_comm (row_scale k (S i))). apply Z.mul_le_mono_nonneg_r;[pose proof (scale_pos k (S i));lia|].
 eapply Z.le_trans;[|exact H]. apply Z.mul_le_mono_nonneg_r;[lia|].
 replace (Z.of_nat (4*h+12)) with (4*Z.of_nat h+12) by lia. rewrite Z.pow_add_r,Z.pow_mul_r,Z.mul_assoc by lia.
 apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;lia|]. apply Z.mul_le_mono_nonneg_l;[lia|apply Z.pow_le_mono_l;exact Rate].
Qed.
(* And the price at the date h is then below the ceiling. *)
Theorem covered_price k i r h : let d:=mkLd k i in (3<=k)%nat -> covers k i (capital d r) h -> rowPrice d r h<=dM d.
Proof.
 intros d K [B H]. pose proof (lamT_ge i) as L. pose proof (size_costs.A_big _ (proj1 (regA_PL k (S i) K))) as R. pose proof (kap_all k i K) as C.
 enough (M:capital d (rowPrice d r h)<capital d (dM d+1)) by (apply (proj2 (price_strict (lamT i) (kapT k i) _ _ ltac:(lia))) in M;lia).
 unfold rowPrice. change (passAt (dlam d) (dkap d) r h (h/2)) with (valueAt d r h (h/2)). rewrite mass_mark.
 pose proof (Z.mul_le_mono_nonneg_r _ _ _ (Z.lt_le_incl _ _ B) (gain_rate (lamT i) h ltac:(lia))) as G.
 change (dlam d) with (lamT i). unfold row_scale in H. unfold capital at 2. unfold vL,dM,dD0. change (dlam d) with (lamT i). change (dkap d) with (kapT k i). change (dP d) with (PL k (S i)).
 set (x:=p4 (PL k (S i))) in *. rewrite <-Z.mul_assoc in H. set (m:=(3*lamT i)^_*_) in *. set (g:=gainAt _ _ _*_) in *. clearbody m g. nia.
Qed.
Local Transparent lamT childWeight.
Local Opaque Yq P0K rootDateO lastTurnO.
(* The last turn is the first one that is not full. The largest charge of the first turn has 92 to 97 bits beyond 2k at every level,
   and each turn adds almost 36 bits. *)
Local Transparent lastTurnO.
Theorem turn_date o k : (4<=k)%nat -> let q:=lastTurnO o k in
 turnFull o k q=false /\ (forall i,(i<q)%nat -> turnFull o k i=true) /\
 1151*(Z.of_nat q-1)+(32*(2*Z.of_nat k+93)+2302)<=32*(pK k+seedBits o+5) /\ pK k+seedBits o<=36*Z.of_nat q+(2*Z.of_nat k+166).
Proof.
 intro K. pose proof (root_turn.budget_size k K) as Room. pose proof (seed_bits o) as N.
 pose proof (fun u e=>seed_meets o k _ _ _ e (band_mul _ _ _ _ _ _ (band_two (75*1021*256*1021) 34 35 ltac:(lia) ltac:(lia)) (band_pow _ _ _ (Z.of_nat (S (S u))) plain ltac:(lia)))) as Bits.
 refine (first_unpaid (turnFull o k) (P0K k) 1151 36 (32*(2*Z.of_nat k+93)+2302) (2*Z.of_nat k+166) (32*(pK k+seedBits o+5)) (pK k+seedBits o) _ _ _);
  [intros u T;unfold turnFull,firstAmount in T;rewrite date_amount in T by lia;pose proof (Z.pow_nonneg 2 (pK k) ltac:(lia)) as B..|unfold pK in *;lia].
 - apply Z.ltb_lt in T. pose proof (proj1 (Bits u 4 ltac:(lia)) ltac:(unfold base_power;lia)). lia.
 - apply Z.ltb_ge in T. pose proof (proj2 (Bits u 3 ltac:(lia)) ltac:(unfold base_power;lia)). lia.
Qed.
Local Transparent Yq P0K rootDateO.
Local Open Scope nat_scope.
Local Opaque lastTurnO.
Lemma turn_room o k : 4<=k -> 35*lastTurnO o k+2*k+94<P0K k.
Proof.
 intro K. destruct (turn_date o k K) as (_ & _ & H & _). pose proof (seed_bits o). pose proof (root_turn.budget_size k K). unfold pK in *. lia.
Qed.
(* Both starts have at least 24 entries left after the pairs of the turn,
   including the four pairs that may still be crossed. *)
Lemma turn_limit o n q :
 let k:=level n in 35*q+2*k+94<P0K k -> 2*pairsO o q+24<=cntA (S n) o.
Proof.
 intros k H. pose proof (list_length o (S n)) as C. cbv zeta in C. change (S (S n)+2) with k in C.
 pose proof (root_turn.budget_size k ltac:(unfold k,level;lia)) as D.
 unfold pK in *.
 unfold pairsO. destruct o;cbn [origin] in *;destruct (Nat.even (S n));lia.
Qed.
Lemma space_turnsO o m h : 2*h+10<=cntA m o -> 4<=trail_end.turnsLeftO o m h.
Proof.
 intro N. unfold trail_end.turnsLeftO,trail_end.leftCountO.
 apply Nat.div_le_lower_bound;[lia|]. destruct (Nat.even _);lia.
Qed.
Local Transparent lastTurnO.
Lemma big_gap k X : (3*p4 (upperP k)<=Z.of_N X)%Z -> (12*p4 (PK k)+64<=Z.of_N X)%Z.
Proof.
 intro H. pose proof (compare_p4 (PK k+4) (upperP k) ltac:(unfold upperP,Pnx;lia)) as U.
 replace (PK k+4) with (S (S (S (S (PK k))))) in U by lia. rewrite !fourS in U.
 pose proof (four_pos (PK k)). lia.
Qed.
Local Opaque valueAt wideMarker.
Lemma price_ranged P x : RegSz P -> (0<=x<=AP P)%Z -> ranged P (Z.to_N (KR P+4-3*x)).
Proof.
 intros R X. rewrite (AP_R _ R) in X. rewrite (KR_R _ R).
 pose proof (L_A P) as A. pose proof (size_costs.A_big _ R). unfold ranged. lia.
Qed.
Local Transparent valueAt wideMarker.
Local Open Scope Z_scope.
Definition endBounds P g := ranged P g /\ rN g=3%nat.
Lemma end_form P g : 6<=g<=64*p4 P -> g mod 4=3 -> endBounds P (Z.to_N g).
Proof.
 intros G D. split;[unfold ranged;lia|].
 apply Nat2Z.inj. unfold rN. rewrite N_nat_Z,N2Z.inj_mod. change (Z.of_N 4) with 4. lia.
Qed.
(* Its amount is a link of a nonnegative price, so it is above the floor of a row. *)
Lemma first_price b k : (3<=k)%nat -> row_price_level.lo2K k<=token_balance.balanceAt k (12-3*pair_three.origin b) (1-pair_three.origin b).
Proof.
 intro K. apply (link_floor 256 (crK k) (PK k));[exact (regA_PL k 0 K)|lia|unfold crK; pose proof (four_pos k);lia|]. apply merge_token.merge_token.rem_nonneg;[exact K|destruct b;unfold pair_turn.expOK;cbn;lia].
Qed.
(* The price of the root against the ceiling is its mass against the limit, so rootDateO is its first unpaid date. *)
Lemma root_mass_limit o k q : (rowPrice (root k) (before o k) q<=dM (root k) <-> increase q*startMass o k<=limitMass k)%Z.
Proof. change (increase q*startMass o k)%Z with (gainAt (dlam (root k)) q (q/2)*capital (root k) (before o k))%Z. rewrite <-mass_mark. exact (price_order lam2 _ _ _ ltac:(unfold lam2;lia)). Qed.
Theorem root_date o k : (4<=k)%nat -> let C:=rootDateO o k in let x:=rowPrice (root k) (before o k) in
 dM (root k)<x C /\ (forall i,(i<C)%nat -> x i<=dM (root k)) /\
 1183*(Z.of_nat C-1)+32*(2*Z.of_nat k+130)<=32*(pK k+seedBits o+1) /\ pK k+seedBits o<=37*Z.of_nat C+(2*Z.of_nat k+136).
Proof.
 intro K. pose proof (root_turn.budget_size k K) as Room. pose proof (seed_bits o) as N. pose proof (root_mass_limit o k) as Mass.
 destruct (first_unpaid (rootPaid o k) (S (P0K k)) 1183 37 (32*(2*Z.of_nat k+130)) (2*Z.of_nat k+136) (32*(pK k+seedBits o+1)) (pK k+seedBits o))
  as (Stop & Paid & Bounds);[..|split;[exact (proj1 (Z.leb_gt _ _) Stop)|split;[intros i I;exact (proj1 (Z.leb_le _ _) (Paid i I))|exact Bounds]]].
 - intros u T. apply Z.leb_le,Mass in T. pose proof (proj1 (root_bits o k u 0 ltac:(lia) ltac:(lia)) ltac:(lia)). lia.
 - intros u T. apply Z.leb_gt in T. pose proof (proj2 (root_bits o k u 0 ltac:(lia) ltac:(lia)) ltac:(specialize (Mass u);lia)). lia.
 - unfold pK in *. lia.
Qed.
Local Open Scope nat_scope.
Local Opaque valueAt wideMarker.
Definition plainRow d r :=
 viable d r /\ dP d mod 4=0 /\
 (forall x,(dlam d*x+dkap d) mod 4=3)%Z.
Lemma plain_size d r : plainRow d r -> RegA (dP d).
Proof. intro P. exact (proj1 (proj1 (proj1 P))). Qed.
Lemma plain_digit d r u j : plainRow d r -> j<u ->
 (valueAt d r u j mod 4=3)%Z.
Proof.
 intros [_ [_ B]] H. destruct u as [|u];[lia|].
 rewrite aged_mark by lia. apply B.
Qed.
(* So every later number of the row that is in range lands. *)
Lemma plain_lands d r u j : plainRow d r -> j<u -> (valueAt d r u j<=AP (dP d))%Z -> Lands (dP d) (valueAt d r u j).
Proof. intros P J B. pose proof (plain_digit d r u j P J). pose proof (floor_at d r u j (proj1 P)) as F. unfold dlo in F. repeat split;lia. Qed.
Definition pricesFit d r u m :=
 length (passGaps d r u m)=m /\ Forall (ranged (dP d)) (passGaps d r u m).
Lemma tags_before d r u m :
 plainRow d r ->
 (forall j,j<m -> (valueAt d r u j<=AP (dP d))%Z) ->
 pricesFit d r (S u) m.
Proof.
 intros R H. pose proof (proj1 R) as V. pose proof (proj1 (proj1 (proj1 V))) as L.
 unfold pricesFit,passGaps,gapsOf,saved,ledger. cbn [pred].
 split;[rewrite !length_map,length_seq;reflexivity|].
 rewrite !Forall_map. apply Forall_forall. intros i I. apply in_seq in I.
 change (ranged (dP d) (Z.to_N (KR (dP d)+4-3*valueAt d r u i))).
 apply price_ranged;[exact L|]. split;[|apply H;lia].
 exact (Z.le_trans _ _ _ (row_table.dlo_pos d) (floor_at d r u i V)).
Qed.
Lemma emitted_tags d r u :
 plainRow d r -> pricesFit d r (S u) (wideMarker d r u).
Proof.
 intro P. destruct (usable d r u) as [H B].
 apply tags_before;[exact P|].
 exact B.
Qed.
Local Transparent valueAt wideMarker.
Local Open Scope Z_scope.
Lemma lean_cost P x z :
 RegSz P -> AP P<x<token_balance.tollL P -> 0<=3*z<=x ->
 let D:=token_balance.tollL P-x in let g:=KR P+4-3*z in
 0<=g /\ 3*D+12<=64*p4 P /\ p4 P<=g-4*D-12<=64*p4 P.
Proof.
 intros A H V D g. unfold g,D in *. rewrite (AP_R _ A),(UK_R _ A) in H.
 rewrite (KR_R _ A),(UK_R _ A).
 pose proof (L_A P). pose proof (A_big _ A). lia.
Qed.
Local Open Scope nat_scope.
(* The first date over the limit is at least 50. *)
Lemma origin_age o k : 4<=k -> 50<=rootDateO o k.
Proof.
 intro K. destruct (root_date o k K) as (_ & _ & _ & H). pose proof (seed_bits o).
 pose proof (root_turn.budget_size k K). lia.
Qed.
Local Open Scope Z_scope.
