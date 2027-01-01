(* The turn of the root: a walk through its pairs and then the shift, and the visit that goes beyond the rows. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require machine_rules mass_growth rear_forms register_end register_state root_date_index root_shift row_ascent row_price_bounds
 row_price_level size_costs size_level tape_walk token_formula token_tests train_left visit_leave pair_turn.
From L3 Require Import root_amount row_table row_visit token_balance visit_step.
Import ListNotations.
Import rear_forms machine_rules row_visit pair_place token_balance root_shift root_date_index row_ascent visit_leave register_end register_state
 visit_step token_formula pair_turn root_amount mass_growth row_price_bounds row_price_level row_table visit_threshold.
Local Open Scope nat_scope.
(* It begins with a marker, however it was left. *)
Lemma right_marker k v : exists X,right_at k v=tape_walk.mk6 *> X.
Proof. destruct k;[|eexists;reflexivity|];eexists;exact (train_left.train_S _ _ _ _). Qed.
Lemma room_budget o m Q : roomAtO o m Q -> budgetO o m Q.
Proof. intro M. exact (conj (room_list o m Q M) (pair_place.gates_full _ _ _ (room_gates o m Q M _ (le_n _)))). Qed.
Definition beforeShiftO (o:bool) m Q (out:side) c :=
 let ka:=S m+2 in let b:=indexO o (S Q) in let u:=countO o (S Q) in
 fullGates ka b u /\ c=row_visit.ready (freeLeftO o m Q) ([S0]^^(N.to_nat (carried ka b u-2)) *> out).
(* A turn of the root is a walk up to the shift and then the shift. *)
Theorem shift_first o m X Q c Y :
 let k:=S m+2 in
 freeAtO o m X Q c -> turnsTo (upperP k) (atDateO o k Q) X Y -> exists dst,c -[tm]->+ dst /\ beforeShiftO o m Q Y dst.
Proof.
 intros k H W. eexists. exact (conj (W _ _ _ (proj2 (proj2 H))) (conj (proj2 (proj1 (proj2 H))) eq_refl)).
Qed.
Local Opaque upperP freeAtO.
Theorem shift_on o m Q X c :
 budgetO o m Q -> beforeShiftO o m Q X c ->
 exists dst,c -[tm]->+ dst /\ freeAtO o m X (S Q) dst.
Proof.
 intros (Count & Next) (Full & ->). destruct (next_date o (S Q)) as (Ni & Nt).
 pose proof (pair_place.turn_opened (S m+2) _ _ ltac:(lia) Next) as Paid. rewrite Ni,Nt in Paid. apply (pair_place.next_paid (S m+2) _ _ ltac:(lia) Full) in Paid.
 unfold freeLeftO. rewrite <-(index_line o Q). replace (indexO o Q+16) with (indexO o (S (S Q))) by (unfold indexO;lia).
 exact (shift_return_word o m (S Q) X (conj Count (conj Paid Next))).
Qed.
Local Transparent upperP freeAtO.
(* Every visit that goes beyond the rows: the stop sees only the register, and
   whatever it pays there returns through all rows to the next date. *)
Theorem visit_exit o m Q z Rt c Hold next (Out:side->nat->Prop) :
 let k:=S m+2 in
 budgetO o m Q -> leads (upperP k) (atDateO o k Q) z Rt Hold next -> freeAtO o m (tapeZ (upperP k) z Rt) Q c ->
 (forall l src,Hold l src -> exists R v,Out R v /\ src -[tm]->* row_visit.ready l ([S0]^^v *> R)) ->
 exists R v dst,Out R v /\ c -[tm]->+ dst /\ freeAtO o m (tapeZ (upperP k) (next v) R) (S Q) dst.
Proof.
 intros k Budget Lead Free Pay.
 destruct (Lead _ _ _ (proj2 (proj2 Free))) as (src & k0 & Walk & Stop & Back).
 destruct (Pay _ _ Stop) as (R & v & Fits & Run).
 destruct (shift_on o m Q (tapeZ (upperP k) (next v) R) _ Budget (conj (proj2 (proj1 (proj2 Free))) eq_refl)) as (dst & Move & End).
 exists R,v,dst. split;[exact Fits|]. split;[|exact End].
 exact (evstep_progress_trans _ _ _ _ Walk (evstep_progress_trans _ _ _ _ (evstep_trans _ _ _ _ Run (Back v R)) Move)).
Qed.
Definition creditAt i z f := (3*p4 i-2*power z<=Z.of_nat f)%Z.
Theorem spend i z w f :
 z<w -> w+3<=i -> creditAt i z f ->
 (2*power w<=Z.of_nat f)%Z /\
 forall g, (Z.of_nat f-power w<=Z.of_nat g)%Z -> creditAt i w g.
Proof.
 intros L A C. unfold creditAt in *.
 pose proof (compare_p4 (S (z+3)) (w+3) ltac:(lia)) as G. rewrite fourS in G. pose proof (four_pos (z+3)).
 pose proof (compare_p4 _ _ A). unfold power in *. split;[lia|intros;lia].
Qed.
(* What stands behind the rows, for both origins (o: a line), is what the last register beyond them left: a stopped or a
   dead one of a kind that alternates between the two contacts of a level. behind o r true stands there after a contact of
   a loose row, behind o r false after a turn at the last row; g is the gap that is left, and r the word behind it. *)
Definition rearKind (o a:bool) := if a then (if o then K1 else KE) else (if o then KE else KV).
Definition rearHead (o a:bool) := if o then (if a then 1 else 0) else 1.
Definition behind o r a p g := register_end.leftBy (rearKind o a) (rearHead o a) (p-2) ([S0]^^g *> r).
(* The account of a level: g is at most the first gap, and it still pays for the visits up to the height i. *)
Definition kept i top (Rear:bool->nat->nat->side) (a:bool) h R :=
 exists g,g<=top /\ creditAt i h g /\ Rear a h g=R.
Local Open Scope Z_scope.
(* Logarithms in units of 1/32 of a bit. A product adds the two
   intervals, and a power multiplies both ends by its exponent. *)
Definition band x a b := 0<=a<=b /\ 0<=x /\ 2^a<=x^32<=2^b.
Lemma band_mul x a b y c d :
 band x a b -> band y c d -> band (x*y) (a+c) (b+d).
Proof.
 intros ([A B] & X & L & U) ([C D] & Y & M & V).
 split;[clear - A B C D;lia|]. split;[apply Z.mul_nonneg_nonneg;assumption|].
 rewrite Z.pow_mul_l,!Z.pow_add_r by (clear - A B C D;lia).
 split;apply Z.mul_le_mono_nonneg;try assumption;apply Z.pow_nonneg;lia.
Qed.
Lemma band_pow x a b n :
 band x a b -> 0<=n -> band (x^n) (a*n) (b*n).
Proof.
 intros ([A B] & X & L & U) N. split;[nia|]. split;[apply Z.pow_nonneg;lia|].
 rewrite <-Z.pow_mul_r,(Z.mul_comm n 32),!Z.pow_mul_r by lia.
 split;apply Z.pow_le_mono_l;split;try assumption;apply Z.pow_nonneg;lia.
Qed.
(* A plain factor has almost 36 bits and a marked one almost 38: over 32
   dates less than one bit is missing. *)
Lemma plain : band lam2 1151 1152.
Proof. repeat split;vm_compute;discriminate. Qed.
Lemma marked : band (muL lam2) 1215 1216.
Proof. repeat split;vm_compute;discriminate. Qed.
Lemma band_two x u v : 0<=u<=v -> 2^u<=x<=2^v -> band x (32*u) (32*v).
Proof.
 intros H [L U]. pose proof (Z.pow_nonneg 2 u ltac:(lia)). split;[lia|]. split;[lia|].
 rewrite !(Z.mul_comm 32),!Z.pow_mul_r by lia. split;apply Z.pow_le_mono_l;lia.
Qed.
Lemma band_meets x a b n : band x a b -> 0<=n -> (x<=2^n -> a<=32*n) /\ (2^n<=x -> 32*n<=b).
Proof.
 intros (I & X & L & U) N. pose proof (Z.pow_nonneg 2 n ltac:(lia)).
 split;intro H0;apply (Z.pow_le_mono_r_iff 2);try lia;rewrite (Z.mul_comm 32),Z.pow_mul_r by lia.
 - exact (Z.le_trans _ _ _ L (Z.pow_le_mono_l _ _ 32 (conj X H0))).
 - exact (Z.le_trans _ _ _ (Z.pow_le_mono_l _ _ 32 (conj H H0)) U).
Qed.
(* The seed of an origin: the price of the pair at which its first turn starts. The line starts with 13 to 14 bits less. *)
Definition seedY (o:bool) k := Yq k (if o then 9 else 12) (if o then 2 else 3).
Definition seedBits (o:bool) := if o then 13 else 0.
Lemma seed_bits o : 0<=seedBits o<=13. Proof. destruct o;cbn;lia. Qed.
Lemma seed_band o k : 0<seedY o k /\ band (2^seedBits o*seedY o k) (32*(2*Z.of_nat k+58)) (32*(2*Z.of_nat k+62)).
Proof.
 assert (E:2^13*seedY true k<=seedY false k<=2^14*seedY true k /\ 2^(2*Z.of_nat k+59)<=seedY false k<=2^(2*Z.of_nat k+62)).
 { unfold seedY,Yq,cqK. rewrite ?p4_eq,token_tests.pow4_2 by lia. rewrite !Z.pow_add_r by lia. pose proof (Z.pow_pos_nonneg 2 (2*Z.of_nat k) ltac:(lia) ltac:(lia)).
   change (Z.of_nat (3-2)) with 1. change (Z.of_nat (2-2)) with 0. change (Z.of_nat 12) with 12. change (Z.of_nat 9) with 9. lia. }
 replace (2*Z.of_nat k+59) with (Z.succ (2*Z.of_nat k+58)) in E by lia. rewrite Z.pow_succ_r in E by lia. pose proof (Z.pow_pos_nonneg 2 (2*Z.of_nat k+58) ltac:(lia) ltac:(lia)).
 split;[destruct o;lia|]. apply band_two;[lia|]. destruct o;cbn [seedBits];lia.
Qed.
(* An amount that grows by G from the seed is held against 2^(pK k+e). *)
Lemma seed_meets o k G l h e : band G l h -> 0<=e -> let n:=32*(pK k+seedBits o+e) in
 (G*seedY o k<=2^e*base_power k -> l+32*(2*Z.of_nat k+58)<=n) /\ (2^e*base_power k<=G*seedY o k -> n<=h+32*(2*Z.of_nat k+62)).
Proof.
 intros BG E n. unfold n. pose proof (seed_bits o) as Sb. assert (P:0<=pK k) by (unfold pK;apply Nat2Z.is_nonneg).
 destruct (band_meets _ _ _ (pK k+seedBits o+e) (band_mul _ _ _ _ _ _ BG (proj2 (seed_band o k)))) as [Lo Hi];[lia|].
 replace (2^(pK k+seedBits o+e)) with (2^seedBits o*(2^e*base_power k)) in Lo,Hi by (unfold base_power;rewrite !Z.pow_add_r by lia;ring).
 replace (G*(2^seedBits o*seedY o k)) with (2^seedBits o*(G*seedY o k)) in Lo,Hi by ring.
 pose proof (Z.pow_nonneg 2 (seedBits o) ltac:(lia)) as N.
 split;intro H;[apply Lo|apply Hi];exact (Z.mul_le_mono_nonneg_l _ _ _ N H).
Qed.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque kap2K.
Lemma ceiling_bounds ka : (3<=ka)%nat ->
 0<=4*kap2K ka<=root_power ka /\
 68317413375*(2^20-1)*root_power ka<=2^22*limitMass ka<2^56*root_power ka.
Proof.
 intro K. pose proof (kap_size ka K) as B. pose proof (size_costs.A_big _ (size_costs.regP ka K)) as A.
 pose proof (proj1 (proj1 (regA_PL ka 1 ltac:(lia)))) as W. change (N.to_nat 976<=pair_place.upperP ka)%nat in W.
 pose proof (size_costs.A_big _ (proj1 (regA_PL ka 1 ltac:(lia)))) as Pad. change (size_costs.PL ka 1) with (pair_place.upperP ka) in Pad.
 assert (Up:2^48*p4 (size_level.PK ka)<=root_power ka).
 { unfold root_power,pair_place.upperP. rewrite token_balance.raised_power. set (a:=p4 _) in *.
   assert (1000000*1000000<=a*a) by (apply Z.mul_le_mono_nonneg;lia). replace (a^4) with (a*a*(a*a)) by ring. nia. }
 assert (E:M2K ka=(root_power ka-D02K ka)/4) by reflexivity.
 unfold limitMass,vL,lam2. rewrite E. unfold D02K. fold (pair_place.upperP ka). fold (root_power ka) in Pad. lia.
Qed.
Local Transparent kap2K.
(* The start S of the root against its limit L, with B=2^pK k. The ratio of S*B to L is the seed up to a factor
   between 2^72 and 2^74. Everything about the dates of the root is read from this. *)
Theorem root_ratio o k : (3<=k)%nat -> let S:=startMass o k in let L:=limitMass k in let B:=base_power k in
 (0<L /\ 0<B /\ 0<S) /\ 2^72*seedY o k*L<=S*B<=2^74*seedY o k*L.
Proof.
 intros K S L B. destruct (seed_band o k) as [Y0 _].
 assert (M:S=priceGain k*seedY o k) by (destruct o;[exact (root_mass k 9 2 K ltac:(unfold expOK;lia))|exact (root_mass k 12 3 K ltac:(unfold expOK;lia))]).
 assert (B0:0<B) by (unfold B,base_power,pK;apply Z.pow_pos_nonneg;lia).
 pose proof (gain_bounds k K) as G. fold B in G. pose proof (proj2 (ceiling_bounds k K)) as C. fold L in C.
 replace (root_power k) with (2^32*(B^15*B)) in C by (unfold root_power,upperP;rewrite raised_power,base_four;unfold B;ring).
 set (y:=seedY o k) in *. set (p:=priceGain k) in *. pose proof (Z.pow_pos_nonneg B 15 B0 ltac:(lia)) as P. set (q:=B^15) in *.
 pose proof (Z.mul_pos_pos q B P B0) as Q0.
 assert (R:2^72*L<=p*B<=2^74*L).
 { pose proof (Z.mul_le_mono_nonneg_r _ _ B ltac:(lia) (proj1 G)). pose proof (Z.mul_le_mono_nonneg_r _ _ B ltac:(lia) (proj2 G)).
   rewrite <-(Z.mul_assoc _ q B) in H,H0. clear - C H H0 Q0. generalize dependent (q*B). intros z C H H0 Q0. unfold gainUnit in *. lia. }
 assert (L0:0<L) by (clear - C Q0;generalize dependent (q*B);intros;lia).
 split;[split;[exact L0|split;[exact B0|rewrite M;apply Z.mul_pos_pos;[clear - R L0 B0;nia|exact Y0]]]|].
 rewrite M. replace (p*y*B) with (p*B*y) by ring. rewrite <-!(Z.mul_assoc _ y L),!(Z.mul_comm y L),!Z.mul_assoc. split;apply Z.mul_le_mono_nonneg_r;lia.
Qed.
Local Opaque root_amount.startMass limitMass root_power.
(* What the start reaches after the growth G, against the limit: the seed after the same growth, against 2^pK k. *)
Lemma root_test o k G e : (3<=k)%nat -> 0<=G ->
 (G*startMass o k<=2^e*limitMass k -> G*2^72*seedY o k<=2^e*base_power k) /\ (2^e*limitMass k<=G*startMass o k -> 2^e*base_power k<=G*2^74*seedY o k).
Proof.
 intros K N. destruct (root_ratio o k K) as ((L & B & _) & R1 & R2).
 split;intro H;apply (Z.mul_le_mono_nonneg_r _ _ _ (Z.lt_le_incl _ _ B)) in H;apply (Z.mul_le_mono_pos_r _ _ _ L);
  [apply (Z.mul_le_mono_nonneg_l _ _ _ N) in R1|apply (Z.mul_le_mono_nonneg_l _ _ _ N) in R2];lia.
Qed.
(* The price of the root gains 37 bits a date. For e=0 this is the test of the root. *)
Theorem root_bits o k Q e : (3<=k)%nat -> 0<=e -> let n:=pK k+seedBits o+e in
 (increase Q*startMass o k<=2^e*limitMass k -> 1183*Z.of_nat Q+32*(2*Z.of_nat k+129)<=32*n) /\
 (2^e*limitMass k<=increase Q*startMass o k -> n<=37*Z.of_nat Q+2*Z.of_nat k+136).
Proof.
 intros K E n. pose proof (Nat.div_mod Q 2 ltac:(lia)) as M. pose proof (Nat.mod_upper_bound Q 2 ltac:(lia)).
 assert (I:band (increase Q) (1215*Z.of_nat (Q/2)+1151*Z.of_nat (Q-Q/2)) (1216*Z.of_nat (Q/2)+1152*Z.of_nat (Q-Q/2)))
  by (apply band_mul;apply band_pow;[exact marked|lia|exact plain|lia]).
 assert (C:forall c,0<=c -> band (2^c) (32*c) (32*c)) by (intros;apply band_two;lia).
 destruct (root_test o k (increase Q) e K (proj1 (proj2 I))) as [Paid Over]. unfold n.
 split;intro T;[pose proof (proj1 (seed_meets o k _ _ _ e (band_mul _ _ _ _ _ _ I (C 72 ltac:(lia))) E) (Paid T))
  |pose proof (proj2 (seed_meets o k _ _ _ e (band_mul _ _ _ _ _ _ I (C 74 ltac:(lia))) E) (Over T))];lia.
Qed.
Local Open Scope nat_scope.
Local Opaque lamT row_scale.
Lemma scale_level k : 1<=k -> (3*pK k=23*p4 k-11)%Z.
Proof.
 intro K. pose proof (uK_l k K) as Y. rewrite pK_l. lia.
Qed.
Local Open Scope Z_scope.
(* The amount V pays the visits of the row i up to the date h, at 3l a visit (gain_rate). *)
Definition covers k i V h :=
 0<V /\ 16*(3*lamT i)^Z.of_nat h*V<=row_scale k i.
(* The last date that is surely paid for a row with a rows above it, the
   contact row included. A row makes nine visits before the first visit of
   the next row, and four for each of its visits. *)
Fixpoint bound_age a := match a with O=>9%nat | S b=>(4*bound_age b+12)%nat end.
Lemma age_floor a : (39*a+9<=bound_age a)%nat.
Proof. induction a;cbn [bound_age];lia. Qed.
Lemma bound_exact a : (bound_age a+4=13*4^a)%nat.
Proof. induction a as [|a IH];[reflexivity|]. cbn [bound_age]. rewrite Nat.pow_succ_r'. lia. Qed.
(* The bits of the root and the dates it pays grow by the same factor from
   level to level: 1472/39, almost 37.75 bits for every date. *)
Lemma age_budget k : (3<=k)%nat -> 39*pK k=1472*Z.of_nat (bound_age (k-3))+5745.
Proof.
 intro K. pose proof (scale_level k ltac:(lia)) as E. pose proof (f_equal Z.of_nat (bound_exact (k-3))) as B.
 rewrite Nat2Z.inj_add,Nat2Z.inj_mul,Nat2Z.inj_pow in B. change (Z.of_nat 4) with 4 in B.
 pose proof (p4plus 3 (k-3)) as F. replace (3+(k-3))%nat with k in F by lia. change (p4 3) with 64 in F. rewrite <-p4_eq in B. lia.
Qed.
Lemma budget_size k : (4<=k)%nat -> 36*Z.of_nat k+1815<=pK k.
Proof. intro K. pose proof (age_budget k ltac:(lia)). pose proof (age_floor (k-3)). lia. Qed.
Lemma eight : band 8 96 96.
Proof. repeat split;discriminate. Qed.
Lemma tripled : band (3*lam2) 1202 1203.
Proof. repeat split;vm_compute;discriminate. Qed.
(* The root pays for all its dates up to the bound: a date costs less than
   37.6 bits here. *)
Theorem covers_root o k : (3<=k)%nat ->
 covers k 0 (root_amount.startMass o k) (bound_age (k-3)).
Proof.
 intro K. pose proof (proj1 (root_ratio o k K)) as (X & _ & S). split;[exact S|].
 pose proof (age_budget k K). pose proof (age_floor (k-3)). pose proof (seed_bits o). set (h:=bound_age (k-3)) in *.
 change (row_scale k 0) with (lam2*root_power k). change (lamT 0) with lam2.
 pose proof (proj2 (proj2 (ceiling_bounds k K))) as C. apply Z.nlt_ge. intro Lt.
 pose proof (band_mul _ _ _ _ _ _ eight (band_pow _ _ _ (Z.of_nat h) tripled ltac:(lia))) as G.
 pose proof (proj2 (root_test o k _ 0 K (proj1 (proj2 G))) ltac:(set (g:=(3*lam2)^_) in *;change lam2 with 68317413376 in Lt;clearbody g;lia)) as T.
 pose proof (proj2 (seed_meets o k _ _ _ 0 (band_mul _ _ _ _ _ _ G (band_two (2^74) 74 74 ltac:(lia) ltac:(lia))) ltac:(lia)) T). lia.
Qed.
Local Transparent lamT row_scale.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Lemma cross_budget I p f :
 p+3<=I -> creditAt I p f -> (power p<=Z.of_nat f)%Z.
Proof.
 intros A H. pose proof (compare_p4 _ _ A). unfold creditAt,power in *.
 lia.
Qed.
