From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require lin3y03_num lin3w43_contact lin3w43_level lin3w48_c_w43_level lin3x05_case lin3w22_mid lin3e774_residue lin3e772_index lin3x05_guard
  lin3e671_law lin3e259_index lin3e695_law lin3e696_last lin3e670_initial lin3w27_under lin3w24_rootg lin3e223_place lin3e257_measured lin3e504_hist lin3e9_unit lin3e227_upper lin3e570_row lin3e573_order lin3e555_order lin3e547_product lin3e83_law lin3e309_factors lin3e697_power lin3w48_fast.
(* lin3xt7_root (worker STRIPS, 2026-12-25): the root class edges are EXACT in the laws; the strips between the root tests are the tests' own.

   1. Occupied root at an odd date: the three laws' premises lowBand (15 charge <= 112 X), midBand (112 X < 15 charge < 15 (8 X + 3 P + 12)),
      highBand (8 X + 3 P + 12 <= charge <= 16 X) meet exactly: occ_tri.  The tests Low (7466), Mid (7999, 281/150), High (15999, 301/150) leave
      the strips 112/60..281/150 X and 2..301/150 X (MAP).  rootOccT tests ONLY the top (contact under 4 X); root_occ_ok gives one of the three laws.
   2. Root at an odd date, the edge between FirstOdd and Extra is AP at C/2, exactly: odd_split.  At an even date First / Void meet the missing root
      (AP < x < toll, no law): even_split.
   3. rootFullT tests ONLY "toll paid at (C+1)/2" (Extra's second conjunct); root_full_ok gives First or Extra, whichever holds (first_dec).
      The 0.000056-bit strip of 280 (underP 31999 against aboveP 2^35) is then not tested at all. *)
Local Open Scope Z_scope.
From L3 Require Import lin3e27_geo lin3e35_kap lin3e83_law lin3e309_factors lin3e546_gate lin3e547_product lin3e555_order lin3e697_power lin3e259_index lin3e92_crossz.
From L3 Require Import lin3i04_start lin3e699_guard lin3i20_start lin3i23_num.
From L3 Require Import lin3w48_pow lin3w48_c_w11_tests lin3w48_fast lin3y03_num.
Local Open Scope Z_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation contact := lin3x05_guard.contact.
Local Notation chargeAt := lin3e772_index.chargeAt.
Local Notation upperP := lin3e223_place.upperP.
Local Notation lowD := lin3e257_measured.lowD.

(* ---------- 1. occupied: trichotomy of the exact premises ---------- *)
Theorem occ_tri k : (rootDate k mod 2=1)%nat ->
 chargeAt (lin3e41_tow.dP (lowD k 3)) (contact k)<=16*4^Z.of_nat (lin3e41_tow.dP (lowD k 3)) ->
 lin3x05_case.lowBand k \/ lin3w22_mid.midBand k \/ lin3w48_c_w43_level.highBand k.
Proof.
 intros O H. unfold lin3x05_case.lowBand, lin3w22_mid.midBand, lin3e774_residue.middle, lin3w48_c_w43_level.highBand, lin3e774_residue.scale. cbv zeta.
 revert H. generalize (chargeAt (lin3e41_tow.dP (lowD k 3)) (contact k)). intro a. generalize (4^Z.of_nat (lin3e41_tow.dP (lowD k 3))). intro X.
 generalize (Z.of_nat (lin3e41_tow.dP (lowD k 3))). intros P H.
 destruct (Z.le_gt_cases (15*a) (112*X)) as [A|A];[left;exact (conj O A)|right].
 destruct (Z.lt_ge_cases a (8*X+3*P+12)) as [B|B];[left;exact (conj A B)|right;exact (conj B H)].
Qed.

Lemma under_up G Y B f : 0<=G -> 0<=Y -> 0<f<=15999 -> (1000*G+f)*Y<=f*B -> (1000*G+15999)*Y<=15999*B.
Proof.
 intros G0 Y0 F H. assert (D:1000*G*Y<=f*(B-Y)) by nia. assert (GY:0<=1000*G*Y) by nia.
 assert (BY:0<=B-Y) by nia. assert (f*(B-Y)<=15999*(B-Y)) by nia. nia.
Qed.

Definition occUpT (k:nat) (C:Z) : bool := Z.odd C &&& (underP k C (topL C) 15999 || underP k C (topL C) 7999 || underP k C (topL C) 7466)%bool.
Definition dateT (k:nat) (C:Z) : bool := (64<=?scaleT k) &&& (4<=?C) &&& limitP k C &&& aboveP k C (topL C) (lam2*2^30+1) 1.
Definition rootOccT (k:nat) (C:Z) : bool := dateT k C &&& occUpT k C.

Lemma date_parts k C : (7<=k)%nat -> dateT k C=true -> rootDate k=Z.to_nat C /\ 64<=lin3e83_law.pK k /\ 4<=C.
Proof.
 intros K H. unfold dateT in H. repeat match goal with X:_ &&& _=true |- _ => apply both in X;destruct X end.
 match goal with X:(64<=?_)=true |- _ => apply Z.leb_le in X;rewrite <-(scale_ok k) in X;rename X into P end.
 match goal with X:(4<=?_)=true |- _ => apply Z.leb_le in X;rename X into C4 end.
 match goal with X:limitP _ _=true, Y:aboveP _ _ _ _ _=true |- _ => pose proof (date_ok k C K P C4 X Y) as E end.
 exact (conj E (conj P C4)).
Qed.

Theorem root_occ_ok k C : (7<=k)%nat -> rootOccT k C=true ->
 Z.of_nat (rootDate k)=C /\ 64<=lin3e83_law.pK k /\ (rootP k Low \/ rootP k Mid \/ rootP k High).
Proof.
 intros K H. unfold rootOccT in H. apply both in H. destruct H as (D & U). destruct (date_parts k C K D) as (E & P & C4).
 split;[rewrite E;exact (cn_val C C4)|]. split;[exact P|].
 unfold occUpT in U. apply both in U. destruct U as (Od & U).
 assert (U':(1000*(lin3e697_power.paired^(C/2)*topL C)+15999)*Yq k 20 5*N1<=15999*(N2*lin3e309_factors.base_power k)).
 { assert (Y0:0<=Yq k 20 5*N1) by (apply Z.mul_nonneg_nonneg;[exact (Z.lt_le_incl _ _ (y_pos k K))|vm_compute;discriminate]).
   assert (G0:0<=lin3e697_power.paired^(C/2)*topL C) by (apply Z.mul_nonneg_nonneg;[apply pn_nn|apply top_nn]).
   assert (Hf:exists f, 0<f<=15999 /\ (1000*(lin3e697_power.paired^(C/2)*topL C)+f)*Yq k 20 5*N1<=f*(N2*lin3e309_factors.base_power k)).
   { apply Bool.orb_true_iff in U. destruct U as [U|U];[apply Bool.orb_true_iff in U;destruct U as [U|U]|].
     - exists 15999. split;[lia|exact (under_ok k C K C4 _ 15999 (top_nn C) ltac:(lia) U)].
     - exists 7999. split;[lia|exact (under_ok k C K C4 _ 7999 (top_nn C) ltac:(lia) U)].
     - exists 7466. split;[lia|exact (under_ok k C K C4 _ 7466 (top_nn C) ltac:(lia) U)]. }
   destruct Hf as (f & F & Hf). rewrite <-!Z.mul_assoc in Hf|-*. exact (under_up _ _ _ f G0 Y0 F Hf). }
 pose proof (top_gain C C4) as Tg.
 change (lin3e547_product.increase (Z.to_nat C)) with (lin3e555_order.gainAt lam2 (Z.to_nat C) (lin3e259_index.markerAt 2 (Z.to_nat C))) in Tg.
 rewrite <-Tg in U'. rewrite <-E in U'.
 assert (J:(lin3e259_index.markerAt 2 (rootDate k)<=rootDate k)%nat).
 { unfold lin3e259_index.markerAt. pose proof (Nat.Div0.mul_div_le (rootDate k+1) 2). pose proof (Nat.div_mod_eq (rootDate k) 2). lia. }
 pose proof (lin3w43_contact.contact_under k _ _ K P J U') as Ch.
 assert (O:(rootDate k mod 2=1)%nat) by (rewrite E;exact (odd_nat C C4 Od)).
 destruct (occ_tri k O Ch) as [A|[A|A]];cbn [rootP];[left|right;left|right;right];exact A.
Qed.

(* keep: every Low / Mid / High test at an odd date passes rootOccT *)
Theorem keep_occ k C r : (r=Low \/ r=Mid \/ r=High) -> Z.odd C=true -> rootT k r C=true -> rootOccT k C=true.
Proof.
 intros R Od H. unfold rootT in H. unfold rootOccT,dateT,occUpT. apply both in H. destruct H as (H & T). rewrite H,Od. cbv beta iota.
 destruct R as [R|[R|R]];subst r;cbn [classT] in T;repeat match goal with X:_ &&& _=true |- _ => apply both in X;destruct X end;
 repeat match goal with X:?u=true |- _ => rewrite X end;rewrite ?Bool.orb_true_r;reflexivity.
Qed.

(* ---------- 2. First / Extra / Void: exact splits ---------- *)
Lemma first_dec k C : lin3e695_law.rootFirst k C \/ ~lin3e695_law.rootFirst k C.
Proof.
 unfold lin3e695_law.rootFirst. cbv zeta.
 set (d:=lowD k 3). set (x:=lin3e570_row.rowPrice d (lin3e504_hist.due k 0) C).
 destruct (Z.le_gt_cases (lin3e227_upper.tollL (lin3e41_tow.dP d)) x) as [A|A];[left;left;exact A|].
 destruct (Nat.eq_dec (C mod 2) 1) as [O|O];[destruct (Z.lt_ge_cases (lin3e9_unit.AP (lin3e41_tow.dP d)) x) as [B|B];[left;right;exact (conj O B)|]|];
 right;intros [T|[T1 T2]];lia.
Qed.

Theorem odd_split k C : (C mod 2=1)%nat ->
 let x:=lin3e570_row.rowPrice (lowD k 3) (lin3e504_hist.due k 0) C in
 (lin3e9_unit.AP (lin3e41_tow.dP (lowD k 3))<x /\ lin3e695_law.rootFirst k C) \/ (x<=lin3e9_unit.AP (lin3e41_tow.dP (lowD k 3)) /\ (lin3e227_upper.tollL (lin3e41_tow.dP (lowD k 3))<=x -> lin3e695_law.rootFirst k C)).
Proof.
 intros O x. destruct (Z.lt_ge_cases (lin3e9_unit.AP (lin3e41_tow.dP (lowD k 3))) x) as [A|A].
 - left. split;[exact A|]. unfold lin3e695_law.rootFirst. right. exact (conj O A).
 - right. split;[exact A|]. intro T. left. exact T.
Qed.

Theorem odd_not_first k C : (7<=k)%nat -> (C mod 2=1)%nat ->
 lin3e573_order.valueAt (lowD k 3) (lin3e504_hist.due k 0) C (C/2)<=lin3e9_unit.AP (upperP k) <-> ~lin3e695_law.rootFirst k C.
Proof.
 intros K O. split;[exact (lin3w27_under.not_first k C K)|].
 intros NF. destruct (Z.le_gt_cases (lin3e573_order.valueAt (lowD k 3) (lin3e504_hist.due k 0) C (C/2)) (lin3e9_unit.AP (upperP k))) as [A|A];[exact A|].
 exfalso. apply NF. unfold lin3e695_law.rootFirst. cbv zeta. right. split;[exact O|]. exact A.
Qed.

Theorem even_split k C : (C mod 2=0)%nat ->
 let x:=lin3e573_order.valueAt (lowD k 3) (lin3e504_hist.due k 0) C (lin3e259_index.markerAt 2 C) in
 lin3e670_initial.rootEmpty k C \/ (lin3e9_unit.AP (upperP k)<x /\ x<lin3e227_upper.tollL (lin3e41_tow.dP (lowD k 3))) \/ lin3e696_last.rootFull k C.
Proof.
 intros E x. unfold lin3e670_initial.rootEmpty, lin3e696_last.rootFull. cbv zeta. fold x.
 destruct (Z.le_gt_cases x (lin3e9_unit.AP (upperP k))) as [A|A];[left;exact (conj E A)|right].
 destruct (Z.lt_ge_cases x (lin3e227_upper.tollL (lin3e41_tow.dP (lowD k 3)))) as [B|B];[left;exact (conj A B)|right;exact B].
Qed.

(* ---------- 3. First or Extra, one test ---------- *)
Definition rootFullT (k:nat) (C:Z) : bool := dateT k C &&& (aboveP k C (topL C) (lam2*2^37) 3 || classT k First C || classT k FirstOdd C)%bool.

Theorem root_full_ok k C : (7<=k)%nat -> rootFullT k C=true ->
 Z.of_nat (rootDate k)=C /\ 64<=lin3e83_law.pK k /\ (rootP k First \/ rootP k Extra).
Proof.
 intros K H. unfold rootFullT in H. apply both in H. destruct H as (D & U). destruct (date_parts k C K D) as (E & P & C4).
 apply Bool.orb_true_iff in U. destruct U as [U|U];[apply Bool.orb_true_iff in U;destruct U as [U|U]|].
 - split;[rewrite E;exact (cn_val C C4)|]. split;[exact P|]. cbn [rootP]. cbv zeta.
   assert (Fu:lin3e696_last.rootFull k (rootDate k)).
   { pose proof (top_gain C C4) as Tg.
     change (lin3e547_product.increase (Z.to_nat C)) with (lin3e555_order.gainAt lam2 (Z.to_nat C) (lin3e259_index.markerAt 2 (Z.to_nat C))) in Tg.
     rewrite E. apply (lin3w27_under.full_toll k _ K P). rewrite Tg.
     exact (above_ok k C K C4 (topL C) (lam2*2^37) 3 (top_nn C) ltac:(vm_compute;discriminate) ltac:(discriminate) U). }
   destruct (first_dec k (rootDate k)) as [F|F];[left;exact F|right;exact (conj F Fu)].
 - assert (T:rootT k First C=true) by (unfold rootT;unfold dateT in D;rewrite D;exact U).
   destruct (root_ok k First C K T) as (A & B & R). exact (conj A (conj B (or_introl R))).
 - assert (T:rootT k FirstOdd C=true) by (unfold rootT;unfold dateT in D;rewrite D;exact U).
   destruct (root_ok k FirstOdd C K T) as (A & B & R). exact (conj A (conj B (or_introl R))).
Qed.

Theorem keep_full k C r : (r=First \/ r=FirstOdd \/ r=Extra) -> rootT k r C=true -> rootFullT k C=true.
Proof.
 intros R H. unfold rootT in H. unfold rootFullT,dateT. apply both in H. destruct H as (H & T). rewrite H. cbv beta iota.
 destruct R as [R|[R|R]];subst r.
 - rewrite T. rewrite Bool.orb_true_r. reflexivity.
 - rewrite T. rewrite !Bool.orb_true_r. reflexivity.
 - cbn [classT] in T. apply both in T. destruct T as (_ & T). rewrite T. reflexivity.
Qed.
