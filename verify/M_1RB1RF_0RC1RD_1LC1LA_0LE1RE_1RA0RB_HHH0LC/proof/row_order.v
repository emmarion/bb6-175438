(* The prices of a row in order of marker and visit, and one turn of a row that keeps its prices. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require landing_residue mass_growth merge_fee price_register register_state row_ascent row_turns size_costs trail_turn visit_landing.
From L3 Require Import child_enter level_wake root_amount row_ledger row_table row_visit size_regular token_balance visit_step.
Import ListNotations.
Import row_table mass_growth row_ledger row_turns root_amount child_enter visit_step row_visit register_state price_register size_costs visit_landing
 landing_residue row_ascent merge_fee.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition valueAt d r := passAt (dlam d) (dkap d) r.
Definition capital d r := vL (dlam d) (dkap d) r.
Lemma mass_mark d r h j :
 (capital d (valueAt d r h j)=gainAt (dlam d) h j*capital d r)%Z.
Proof. unfold gainAt. rewrite <-Z.mul_assoc. apply pass_mass. Qed.
(* A row that starts in range. *)
Definition viable d r := LvD d /\ (dlo d<=r)%Z.
Lemma capital_pos d r : viable d r -> (0<=capital d r)%Z.
Proof. intros ((_ & L & K) & R). pose proof (dlo_pos d). unfold capital,vL. nia. Qed.
(* All numbers of a row stand in one order, that of their gains. *)
Theorem mark_order d r u j v m :
 viable d r -> j<=u -> u<=v -> j<=m+2*(v-u) -> (valueAt d r u j<=valueAt d r v m)%Z.
Proof.
 intros V J U D. pose proof (proj1 (proj2 (proj1 V))) as L.
 pose proof (Z.mul_le_mono_nonneg_r _ _ _ (capital_pos d r V) (gain_order (dlam d) u j v m ltac:(lia) J U D)) as E.
 rewrite <-(mass_mark d r u j),<-(mass_mark d r v m) in E. unfold capital,vL in E. nia.
Qed.
Lemma row_order d r u v : viable d r -> u<=v -> (rowPrice d r u<=rowPrice d r v)%Z.
Proof.
 intros V H. pose proof (Nat.Div0.mul_div_le u 2). pose proof (Nat.Div0.mul_div_le v 2). pose proof (Nat.Div0.div_le_mono u v 2 H).
 apply mark_order;[exact V|lia..].
Qed.
(* What a row of width C receives as its first balance u when the amount v
   comes back to its parent: v, less at most 9*4^(C+1). It pays the toll. *)
Definition seeds C v u :=
 (p4 C<=u-tollL C<=Z.of_nat v /\ Z.of_nat v-9*p4 (S C)<=u<Z.of_nat v)%Z.
Local Opaque thirdGap.
(* A row that saves a word in the gap v and sends the rest up gives the next row a seed. Saving loses at most 4^(C+1). The bill costs at most
   eight times that, and it is more than the 4a that the fee may gain. *)
Lemma seed_law P x g a b v : let C:=Pnx P in
 RegA P -> (0<=a /\ 4*a<=p4 P)%Z -> (0<=b /\ 4*b<=p4 P)%Z ->
 (0<=hitValue P x (Z.of_N g) /\ 2*hitValue P x (Z.of_N g)<=5*p4 (2*S P+2))%Z -> (64*p4 (S C)<=Z.of_nat (v+2))%Z ->
 seeds C v (further P x g (save P (N.of_nat v) a b)).
Proof.
 intros C R [A U] [B W] [H V] Wide. pose proof (saved_bounds P (N.of_nat v) a b R A B W) as M. rewrite p4plus,nat_N_Z in M.
 pose proof (level_wake.wide_square P (S C) ltac:(unfold C,Pnx;lia)) as E. destruct (bill_bounds _ _ _ R V) as (L & F). specialize (F H).
 pose proof (register_size.compare_p4 P C ltac:(unfold C,Pnx;lia)) as Q.
 pose proof (visit_slot.toll_room C (proj2 (proj2 R))). pose proof (proj2 (pair_amount.costs_positive C (proj2 (proj2 R)))). pose proof (fourS C). pose proof (four_pos C).
 fold C in F,L. unfold seeds,further. lia.
Qed.
Local Transparent thirdGap.
Definition saved d r u j := ledger (dlam d) (dkap d) r u j.
Definition passGaps d r u j := gapsOf (dP d) (saved d r u j).
Definition wideMarker d r u :=
 boundary_at (fun i=>(valueAt d r u i<=?AP (dP d))%Z) (u/2).
Lemma floor_at d r u j : viable d r -> (dlo d<=valueAt d r u j)%Z.
Proof. intro V. exact (Z.le_trans _ _ _ (proj2 V) (mark_order d r 0 0 u j V ltac:(lia) ltac:(lia) ltac:(lia))). Qed.
Lemma price_nonneg d r u : viable d r -> (0<=rowPrice d r u)%Z.
Proof.
 intro V. pose proof (Nat.Div0.mul_div_le u 2).
 exact (Z.le_trans _ _ _ (row_table.dlo_pos d) (floor_at d r u (u/2) V)).
Qed.
Lemma aged_mark d r v i :
 i<=v ->
 (valueAt d r (S v) i=dlam d*valueAt d r v i+dkap d)%Z.
Proof. apply same_marker. Qed.
(* A number grows at least fifty times from one date to the next. *)
Lemma mark_grows d r u j : viable d r -> j<=u -> (0<=50*valueAt d r u j<=valueAt d r (S u) j)%Z.
Proof.
 intros V J. rewrite aged_mark by exact J. pose proof (floor_at d r u j V). pose proof (dlo_pos d). destruct V as ((_ & L & K) & _). nia.
Qed.
Lemma usable d r u :
 let h:=wideMarker d r u in h<=u/2 /\
 (forall i,i<h -> (valueAt d r u i<=AP (dP d))%Z).
Proof.
 intro h.
 destruct (boundary_spec (fun i=>(valueAt d r u i<=?AP (dP d))%Z) (u/2)) as (J & _ & G).
 exact (conj J (fun i I=>proj1 (Z.leb_le _ _) (G i I))).
Qed.
Local Open Scope Z_scope.
(* The ceiling, the last landing and the toll lie within a factor of fifty. *)
Lemma toll_ratio d : LvD d -> 0<=dM d<=AP (dP d) /\ 0<AP (dP d)<tollL (dP d) /\ tollL (dP d)<=2*AP (dP d) /\ tollL (dP d)<=50*dM d.
Proof.
 intros (A & _). pose proof (proj1 A:RegSz (dP d)) as R. pose proof (proj1 R) as H. pose proof (row_constants.p4_lin (dP d) ltac:(lia)).
 pose proof (L_A (dP d)). unfold dM,dD0. rewrite (AP_R _ R),(UK_R _ R). lia.
Qed.
Lemma price_order l c x y :
 2<=l -> (x<=y <-> vL l c x<=vL l c y).
Proof.
 intro H. unfold vL. rewrite <-Z.add_le_mono_r,<-Z.mul_le_mono_pos_l by lia. reflexivity.
Qed.
Lemma price_strict l c x y :
 2<=l -> (x<=y <-> vL l c x<vL l c (y+1)).
Proof.
 intro H. unfold vL. rewrite <-Z.add_lt_mono_r,<-Z.mul_lt_mono_pos_l by lia. lia.
Qed.
Lemma child_positive P l V : 2<=l -> 0<V -> 0<childWeight P l V.
Proof.
 intros L B. unfold childWeight. apply Z.mul_pos_pos;[apply factor_size;lia|].
 apply Z.mul_pos_pos;[unfold muL;lia|]. apply Z.mul_pos_pos;[apply Z.pow_pos_nonneg;lia|exact B].
Qed.
Local Open Scope nat_scope.
Local Opaque valueAt KR.
Definition gapAt d r u i := Z.to_N (KR (dP d)+4-3*valueAt d r (pred u) i).
Local Transparent valueAt KR.
Local Opaque UKg AP.
Local Transparent passGaps.
(* Below the toll the train may land at a smaller size K. The descent
   consumes exactly four times the deficit plus twelve. The same walk
   works on a plain gap, a held fee or a saved word. *)
Definition dropAt P x K := 2<=K<P /\ Lands K (UKg K-(UKg P-x)).
Definition lean_room P x G :=
 (4*(tollL P-x)+12<=Z.of_N G)%Z.
Local Transparent UKg AP.
Lemma adjacent d r u j :
 j<u ->
 (valueAt d r u (S j)=4*valueAt d r u j-3*valueAt d r (pred u) j)%Z.
Proof.
 intro J. destruct u as [|u];[lia|]. apply advance_marker. lia.
Qed.
Lemma reached_bar d r u j :
 j<=u/2 -> (AP (dP d)<valueAt d r u j)%Z ->
 (AP (dP d)<valueAt d r u (wideMarker d r u))%Z /\ wideMarker d r u<=j.
Proof.
 intros J X. destruct (boundary_spec (fun i=>(valueAt d r u i<=?AP (dP d))%Z) (u/2))
  as (L & E & Good). fold (wideMarker d r u) in L,E,Good.
 assert (M:wideMarker d r u<=j).
 { destruct (le_dec (wideMarker d r u) j);[assumption|].
   pose proof (Good j ltac:(lia)) as H. apply Z.leb_le in H. lia. }
 split;[|exact M].
 destruct E as [E|E];[replace (wideMarker d r u) with j by lia;exact X|apply Z.leb_gt;exact E].
Qed.
Lemma cut_row d r u m j : j<=m -> passGaps d r u m=passGaps d r u j++skipn j (passGaps d r u m).
Proof.
 intro J. rewrite <-(firstn_skipn j (passGaps d r u m)) at 1. f_equal.
 unfold passGaps,gapsOf,saved,ledger. rewrite !firstn_map,trail_turn.firstn_seq94 by exact J. reflexivity.
Qed.
Lemma pass_more d r u h :
 passGaps d r u (S h)=passGaps d r u h++[gapAt d r u h].
Proof.
 unfold passGaps,saved,ledger,gapsOf.
 rewrite seq_S,!map_app. reflexivity.
Qed.
Local Open Scope Z_scope.
