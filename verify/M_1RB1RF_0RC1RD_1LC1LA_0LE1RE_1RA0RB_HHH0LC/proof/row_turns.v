(* Four visits of a row make one visit of the next: the slots, the gaps and the gate to the next row. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require mass_growth merge_fee register_state root_date_index root_turn row_ascent row_price_bounds size_costs size_level token_formula
 pair_turn visit_loose_row.
From L3 Require Import child_enter root_amount row_ledger row_table row_visit token_balance visit_step.
Import ListNotations.
Import row_ledger row_table visit_step root_turn visit_slot row_ascent row_ascent row_price_bounds mass_growth child_enter row_visit register_state
 token_balance merge_fee size_level root_amount token_formula pair_place root_date_index size_costs.
Local Open Scope nat_scope.
(* The first date of the block h. Its call is at the date localDate h+3. *)
Definition localDate h := 5+4*h.
Definition rowIn d := inputAt (dlam d) (dkap d).
Definition rowList d r h := ledger (dlam d) (dkap d) r h (h/2).
Definition rowPrice d r h := passAt (dlam d) (dkap d) r h (h/2).
(* A row at the date h: its list is the ledger of that date, so its slot v and what stands behind it say everything.
   A bare gap stands there at the odd dates, a fee at the even ones. *)
Definition rowAt d r h (v:slot) t : list lev := rowWith (dP d) (rowList d r h) v::t.
Definition onDate h v := (h+phaseR v) mod 2=1.
(* The rows climb q times without going beyond themselves. *)
Fixpoint climbs P (f:nat->Z) u q z w : Prop :=
 match q with
 | 0=>z=w
 | S l=>exists v,goesUp P (f u) z v /\ climbs P f (S u) l v w
 end.
Lemma climbs_join P f u q n z v w :
 climbs P f u q z v -> climbs P f (u+q) n v w -> climbs P f u (q+n) z w.
Proof.
 revert u z. induction q as [|q IH];intros u z T Y.
 - destruct T. rewrite Nat.add_0_r in Y. exact Y.
 - destruct T as (t & V & R). exists t. split;[exact V|]. apply (IH (S u) t R).
   replace (S u+q) with (u+S q) by lia. exact Y.
Qed.
(* A visit that meets the slot v leaves the prices of its date, as many as the next date has. *)
Lemma next_count d r h v : onDate h v -> map (passAt (dlam d) (dkap d) r h) (seq 0 (nextCount (h/2) v))=rowList d r (S h).
Proof.
 intro H. unfold rowList,ledger. cbn [pred]. do 2 f_equal. unfold onDate in H.
 pose proof (Nat.div_mod_eq h 2). pose proof (Nat.div_mod_eq (S h) 2). pose proof (Nat.div_mod_eq (h+phaseR v) 2). pose proof (Nat.mod_upper_bound h 2). pose proof (Nat.mod_upper_bound (S h) 2).
 destruct v as [[G [a|]] [b|]];cbn [nextCount phaseR] in *;lia.
Qed.
(* The slot n visits after the date h, from the prices of the row. *)
Fixpoint advanceFields d r h n v :=
 match n with
 | 0=>v
 | S a=>nextSlot (dP d) (rowPrice d r (a+h)) (advanceFields d r h a v)
 end.
Lemma phase_inc d r h n v :
 phaseR v+n<=3 -> phaseR (advanceFields d r h n v)=phaseR v+n.
Proof.
 induction n as [|n IH];cbn [advanceFields];intro H;[lia|]. specialize (IH ltac:(lia)).
 destruct (advanceFields d r h n v) as [[G [a|]] [b|]];cbn [phaseR nextSlot] in *;lia.
Qed.
Local Opaque train_cost save.
Definition feeAt d r h := train_cost (dP d) (rowPrice d r (S h)) (rowPrice d r (S (S h))).
Definition savedAt d r h G := save (dP d) G (rowPrice d r h) (rowPrice d r (S h)).
Definition sentAt d r h G :=
 further (dP d) (rowPrice d r (h+3)) (feeAt d r h) (savedAt d r h G).
Definition keptAt d r h := returnGap (dP d) (rowPrice d r (h+3)) (feeAt d r h).
Local Transparent train_cost save.
(* The date at which the block h begins: three quiet visits, then the call. *)
(* The gap that the block h leaves, and what the next block sends up from it. *)
Definition rowGap d r h := keptAt d r (localDate h).
Definition rowSend d r h := sentAt d r (localDate (S h)) (rowGap d r h).
(* The prices of a block and the first one of the next block, from the first one: a visit at an even date only ages the marker,
   at an odd date it goes one marker further. *)
Lemma block_prices d r h :
 let l:=dlam d in let k:=dkap d in let u:=localDate h in let b:=reG l k (rowPrice d r u) in let c:=scG l k b in
 rowPrice d r (S u)=b /\ rowPrice d r (S (S u))=c /\ rowPrice d r (u+3)=reG l k c /\
 rowPrice d r (localDate (S h))=scG l k (reG l k c).
Proof.
 intros l k u b c. assert (H:forall v q,2*q<=v<2*q+2 -> rowPrice d r v=passAt l k r v q).
 { intros v q E. unfold rowPrice. f_equal. symmetry. apply (Nat.div_unique _ 2 q (v-2*q));lia. }
 unfold c,b. rewrite (H u (2+2*h)),(H (S u) (3+2*h)),(H (S (S u)) (3+2*h)),(H (u+3) (4+2*h)),(H (localDate (S h)) (4+2*h)) by (unfold u,localDate;lia).
 replace (u+3) with (S (S (S u))) by lia. replace (localDate (S h)) with (S (S (S (S u)))) by (unfold u,localDate;lia).
 assert (C:passAt l k r (S (S u)) (3+2*h)=scG l k (reG l k (passAt l k r u (2+2*h)))) by (rewrite same_marker by (unfold u,localDate;lia);reflexivity).
 split;[reflexivity|]. split;[exact C|]. split;[exact (f_equal (reG l k) C)|].
 rewrite same_marker by (unfold u,localDate;lia). exact (f_equal (fun x=>scG l k (reG l k x)) C).
Qed.
Local Open Scope Z_scope.
Definition childWeight P l V := factor P l*(muL l*(l^3*V)).
Local Open Scope nat_scope.
(* The child starts with the amount actually sent at the first
   request. Every later amount advances by its own row update. *)
Definition sendNext d := scG (lamNext (dlam d)) (kapLv (dlam d) (dkap d) (dP d)).
Definition childClock d r h := Nat.iter h (sendNext d) (rowSend d r 0).
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Lemma wide_roomy P y : RegA P -> (p4 (2*P+7)<=Z.of_nat (y+2))%Z -> roomy P (N.of_nat y,None,None).
Proof.
 intros R Y. replace (2*P+7) with (P+P+7) in Y by lia. rewrite !p4plus in Y. change (p4 7) with 16384%Z in Y. apply (bare_roomy P _ R). unfold rich.
 pose proof (size_costs.A_big _ (proj1 R)). lia.
Qed.
Lemma loose_roomy P u : RegA P -> (3072*p4 (P+P)<=u)%Z -> roomy P (sixGap P,Some (Z.to_N (u-tollL P)),None).
Proof.
 intros R U. pose proof (toll_room P (proj1 R)) as T. pose proof (size_costs.A_big P (proj1 R)). rewrite fourS in T. rewrite p4plus in U.
 split;[reflexivity|]. cbn [slotFloor]. lia.
Qed.
Definition singleton P v := [loose P v].
Definition thirdLength x := (x-9)/4.
Lemma third_tail x : 9<=x -> localDate (S (thirdLength x))<=x<=localDate (S (thirdLength x))+3.
Proof.
 intro H. unfold localDate,thirdLength. pose proof (Nat.div_mod (x-9) 4 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (x-9) 4 ltac:(lia)). lia.
Qed.
Fixpoint boundary_at (ok:nat->bool) (m:nat) :=
 match m with 0=>0 | S j=>let i:=boundary_at ok j in if ok i then S i else i end.
Lemma boundary_spec ok m :
 let u:=boundary_at ok m in u<=m /\ (u=m \/ ok u=false) /\
 forall i,i<u -> ok i=true.
Proof.
 induction m as [|m IH];[cbn;split;[lia|split;[left;reflexivity|intros;lia]]|].
 cbn [boundary_at]. destruct IH as (L & E & H).
 destruct (ok (boundary_at ok m)) eqn:G.
 - split;[lia|]. split;[destruct E;[left;lia|discriminate]|].
   intros i I. destruct (Nat.eq_dec i (boundary_at ok m)) as [->|N];[exact G|apply H;lia].
 - split;[lia|]. exact (conj (or_intror G) H).
Qed.

(* A paid date costs at least l and an unpaid one at most h a date. If the
   range is long enough, the search ends at the first unpaid date, and
   both estimates hold there. *)
Lemma first_unpaid (ok:nat->bool) m (l h a b x y:Z) :
 (forall u,ok u=true -> l*Z.of_nat u+a<=x)%Z -> (forall u,ok u=false -> y<=h*Z.of_nat u+b)%Z ->
 (a<=x+l /\ x<l*Z.of_nat m+a)%Z -> let u:=boundary_at ok m in
 ok u=false /\ (forall i,i<u -> ok i=true) /\ (l*(Z.of_nat u-1)+a<=x)%Z /\ (y<=h*Z.of_nat u+b)%Z.
Proof.
 intros Paid Over [Low Far] u. destruct (boundary_spec ok m) as (_ & E & B). fold u in E,B.
 assert (Stop:ok u=false).
 { destruct E as [E|E];[|exact E]. destruct (ok u) eqn:T;[|reflexivity]. apply Paid in T. rewrite E in T. lia. }
 split;[exact Stop|]. split;[exact B|]. split;[|exact (Over u Stop)].
 destruct u as [|v];[lia|]. specialize (Paid v (B v (Nat.lt_succ_diag_r v))). lia.
Qed.
(* The first date at which the price of the root is above its ceiling. *)
Definition rootPaid o k u := (rowPrice (root k) (before o k) u<=?dM (root k))%Z.
Definition rootDateO o k := boundary_at (rootPaid o k) (S (P0K k)).
Local Open Scope Z_scope.
Local Opaque Yq pK P0K.
(* From date to date the amount asked grows by the factor of the root. *)
Lemma date_amount o k q : (3<=k)%nat -> amount k (indexO o q) (countO o q)=lam2^Z.of_nat q*seedY o k.
Proof.
 intro K. induction q as [|q IH];[destruct o;exact (eq_sym (Z.mul_1_l _))|]. destruct (next_date o q) as (-> & ->). pose proof (date_line o q) as L.
 assert (E:pair_turn.expOK (indexO o q) (2+countO o q)) by (unfold pair_turn.expOK;lia).
 replace (indexO o q+8)%nat with (indexO o q+6+2)%nat by lia. rewrite amount_two,turn_amount,IH,Nat2Z.inj_succ,Z.pow_succ_r by (try exact E;unfold pair_turn.expOK in *;lia).
 change lam2 with (1021*256*1021*256) at 2. ring.
Qed.
(* The first amount asked at date q, and the test that the turn can be made: its last merge is full.
   The last turn is the first one that cannot. *)
Definition firstAmount o k q :=
 pair_place.amount k (indexO o (S (S q))) (countO o (S (S q))).
Definition turnFull o k q := 75*(1021*(256*(1021*firstAmount o k q))) <? 11*2^pK k.
Definition lastTurnO o k := boundary_at (turnFull o k) (P0K k).
Lemma full_turn o k q : (3<=k)%nat -> turnFull o k q=true -> fullGates k (indexO o (S (S q))) (countO o (S (S q))).
Proof.
 intros K P. pose proof (date_line o (S (S q))) as L. assert (E:pair_turn.expOK (indexO o (S (S q))) (2+countO o (S (S q)))) by (unfold pair_turn.expOK;lia).
 split;[exact E|]. split;[unfold pair_turn.expOK in *;lia|]. rewrite (pair_place.turn_amount k _ _ E). exact (proj1 (Z.ltb_lt _ _) P).
Qed.
Local Transparent Yq pK P0K.
Local Opaque factor lamT.
Local Transparent factor lamT.
Local Open Scope nat_scope.
(* The seed of the contact row. *)
Definition largeEntry P u := (3072*p4 (P+P)<=u<=2*p4 (Pnx P))%Z.
