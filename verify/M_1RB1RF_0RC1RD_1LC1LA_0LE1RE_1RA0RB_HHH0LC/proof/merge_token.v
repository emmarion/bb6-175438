(* A merge from its token, debt and gap: the register it leaves and the counter it adds. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require merge_full pair_first pair_turn token_window.
From L3 Require Import row_visit size_regular size_row register_size.
Import ListNotations.

Module merge_token.
Import row_gaps size_level machine_rules sweep_round register_round register_jump price_register register_state register_head word_value(Ew, edg)
 register_cells train_left register_end row_visit pair_first visit_landing merge_full sweep_tape pair_turn token_window token_formula raw_register.
Local Open Scope Z_scope.

Local Open Scope nat_scope.
(* Keep the whole register, including its actual gap, when handing
   it to the next word. Neither the word nor the next step needs a
   canonical representative for that gap. *)
Definition holding s B l r c :=
 exists W G n, Rep s W G /\ n+clS s W+N.to_nat G=B /\
 c=cfgS s W l n ([S0]^^(N.to_nat G) *> r).
Lemma pass_word s word len s' B l r c :
 reading_step.StepOKL s word len s' -> holding s B l (word r) c ->
 exists dst, c -[tm]->* dst /\ holding s' (B+len) l r dst.
Proof.
 intros Run (W & G & n & R & <- & ->).
 destruct (reading_step.step_run _ _ _ _ _ _ Run R l n r) as (X & T & m & A & P & E).
 eexists. split;[exact P|]. exists X,T,m. exact (conj A (conj E eq_refl)).
Qed.
Lemma holding_word k Hd q I W G n B l r : Letters (k,Hd,q,I) W G -> (0<=Ew W)%Z -> n+cl k Hd W+N.to_nat G=B ->
 holding (k,Hd,q,I) B l r (cfgK k Hd W l n ([S0]^^(N.to_nat G) *> r)).
Proof. intros L P E. destruct (of_letters _ _ _ _ _ _ L P) as (x & R & C & M). exists x,G,n. rewrite M,C. auto. Qed.
(* What a fall leaves is such a register: what it reads and the cells it holds follow from V, B and the gap. *)
Lemma leaves_holds q V B X h l r : fall_early.leaves q V B X -> 24*q+40<=h -> exists c M,
 X (N.of_nat h) l r -[tm]->* c /\ (Z.of_nat M=B+Z.of_nat (6*q+11+h))%Z /\ holding (KE,[],q,(V+4-Z.of_nat h)%Z) M l r c.
Proof.
 intros (_ & W) H. destruct (W (N.of_nat h) ltac:(lia)) as (x & n & G & R & _ & C & Run). rewrite nat_N_Z in *.
 do 2 eexists. split;[exact (Run l r)|]. split;[|exists x,G,n;exact (conj R (conj eq_refl eq_refl))]. lia.
Qed.
Definition massO p B y := B+trainMass p+(10+y).
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Open Scope nat_scope.
Definition sizeM ka := PEof (PK ka).
Definition countT ka := tsize (P0K ka).
Local Open Scope Z_scope.
Import register_state size_row size_costs.
(* A register of size q that stands in the upper bank with its debit D. *)
Definition looseStop q (l r:side) c := exists D B,
 (p4 q<=2*D<3*p4 q /\ Z.of_nat B<=256*p4 q)%Z /\ holding (KE,[],q,D) B l r c.
(* Behind h blanks the word of a small price r is such a register. *)
Lemma merged_holds P r C h l R : RegA P -> 0<=r -> 4*r<=p4 P -> merges P r C -> (24*PEof P+40<=h)%nat -> 2*Z.of_nat h<=p4 (PEof P) ->
 exists c, C l (train_left.train train_left.Long P h R) -[tm]->* c /\ looseStop (PEof P) l R c.
Proof.
 intros S0 R0 U M H Hh. pose proof (row_constants.p4_lin (PEof P) ltac:(unfold PEof;pose proof (proj1 (proj1 S0));lia)) as Pl. pose proof (price_charge.merge_floor P S0 r R0) as F. pose proof (A_big P (proj1 S0)). pose proof (price_charge.bill_below P S0 r 17 ltac:(lia)) as Up.
 destruct (leaves_holds (PEof P) _ _ _ h l R M H) as (c & B & Run & N & Hold).
 cbv beta in Run. rewrite Nat2N.id in Run. exists c. split;[exact Run|]. do 2 eexists. split;[|exact Hold].
 pose proof (L_A P). pose proof (OG_PE P). assert (p4 P<=p4 (PEof P)) by (apply compare_p4;unfold PEof;lia).
 split;[lia|]. unfold mergeUnits,mergeValue in *. lia.
Qed.
Local Open Scope nat_scope.
Definition values ka i t := tok1 ka i :: map (tokJ ka i) (seq 2 t).
Definition blocks ka i t := rev (map Z.to_N (values ka i t)).
Definition enables ka i t :=
 expOK i (2+t) /\ (capK ka <= tokJ ka i (2+t))%Z.
Lemma more_block ka i t :
 blocks ka i (S t)=Z.to_N (tokJ ka i (2+t))::blocks ka i t.
Proof.
 unfold blocks. replace (values ka i (S t)) with (values ka i t++[tokJ ka i (2+t)]) by (unfold values; rewrite seq_S,map_app; reflexivity).
 rewrite map_app,rev_app_distr. cbn [map rev app]. reflexivity.
Qed.
Lemma rem_nonneg ka i j : 3<=ka -> expOK i j -> (0<=remT ka i j)%Z.
Proof. intros K E. pose proof (rem_low ka i j K E). lia. Qed.
Lemma enable_down ka i t j :
 3<=ka -> enables ka i t -> 2<=j<=2+t ->
 expOK i j /\ (capK ka<=tokJ ka i j)%Z.
Proof.
 intros K (V & C) H.
 unfold expOK in *. pose proof (tokJ_anti ka i j (2+t) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)). split;lia.
Qed.
(* The last landing of a walk, in front of the gap H: the price is the remainder of token 2+t. *)
Definition arrives ka i t H l r c :=
 let P:=PK ka in let z:=remT ka i (2+t) in (0<=z)%Z /\
 exists C, contactOver P H z C /\ c=C (ls l (btoks (blocks ka i t))) r.
End merge_token.

Module pair_walk.
Import visit_landing size_level token_window token_formula pair_turn row_visit size_costs.
Local Open Scope nat_scope.
(* Every accepted contact lands: its price is odd and in range. *)
Lemma lands_at ka i j : 3<=ka -> expOK i j -> (capK ka<=tokJ ka i j)%Z -> Lands (PK ka) (remT ka i j).
Proof. intros K E C. pose proof (remT_range ka K i j E C). pose proof (rem_four ka K i j E). repeat split;lia. Qed.
(* The affine size step P -> 4P+8 becomes multiplication by four
   in the coordinate 3P+8. This holds from the initial row onward. *)
Lemma pl_balance k i : 3*PL k i+8=4^i*(3*PK k+8).
Proof.
 induction i as [|i IH].
 - cbn [PL Nat.pow]. lia.
 - change (PL k (S i)) with (Pnx (PL k i)). unfold Pnx.
   rewrite Nat.pow_succ_r', <-Nat.mul_assoc. lia.
Qed.
Lemma scale_four ka : 3<=ka -> PK ka mod 4=0.
Proof. intro K. apply Nat2Z.inj. rewrite Nat2Z.inj_mod. exact (P_four ka K). Qed.
Lemma enabled_rem k i t : 3<=k -> merge_token.enables k i t -> (0<=remT k i (2+t)<=8*p4 (PK k))%Z.
Proof.
 intros K (V & C). pose proof (remT_range k K i (2+t) V C). pose proof (AP_top (PK k)) as A.
 rewrite fourS in A. lia.
Qed.
End pair_walk.
