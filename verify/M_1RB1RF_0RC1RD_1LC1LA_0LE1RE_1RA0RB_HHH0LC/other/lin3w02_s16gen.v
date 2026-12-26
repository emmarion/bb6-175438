From L3 Require lin3e27_geo lin3e547_amount lin3e699_guard lin3e699_pin lin3e787_stop lin3e83_law lin3f51_turn lin3v04_band.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e27_geo lin3e83_law lin3e547_amount.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque Yq pK lin3e35_kap.P0K lin3e137_cnt.cntA lin3e696_room.lastRoom.
From L3 Require Import lin3e699_guard.
Local Open Scope Z_scope.
Local Opaque lastTurn.
From L3 Require Import lin3e699_pin lin3e787_stop lin3e547_amount.
Local Open Scope Z_scope.
Local Opaque Yq pK lin3e35_kap.P0K lastTurn Z.pow.
Lemma lam2_num : lam2=68317413376.
Proof. vm_compute. reflexivity. Qed.
Lemma measured_step k q : lin3e699_pin.measured k (S q)=lam2*lin3e699_pin.measured k q.
Proof.
 unfold lin3e699_pin.measured.
 replace (Z.of_nat (S q+2)) with (Z.succ (Z.of_nat (q+2))) by lia.
 rewrite Z.pow_succ_r by lia. ring.
Qed.
Lemma measured_pos k q : 0<lin3e699_pin.measured k q.
Proof.
 unfold lin3e699_pin.measured. apply Z.mul_pos_pos.
 - refine (Z.lt_le_trans _ _ _ _ (proj1 (firstY k))). apply Z.pow_pos_nonneg;lia.
 - apply Z.pow_pos_nonneg;[rewrite lam2_num;reflexivity|lia].
Qed.
Lemma charge_measured k q : charge k q=160*1021*256*1021*lin3e699_pin.measured k q.
Proof. unfold charge,lin3e699_pin.measured. reflexivity. Qed.
Theorem turn_band k q :
 (7<=k)%nat ->
 2^pK k<=160*1021*256*1021*lin3e699_pin.measured k (S q) ->
 160*1021*256*1021*lin3e699_pin.measured k (S q)<lam2*2^pK k ->
 lastTurn k=S q.
Proof.
 intros K A B. apply (lin3f51_turn.turn_pin k q K).
 - rewrite charge_measured. rewrite measured_step,lam2_num in B.
   revert B. generalize (lin3e699_pin.measured k q),(2^pK k). intros y a B. lia.
 - rewrite charge_measured. exact A.
Qed.
Theorem stop_turn k q :
 (7<=k)%nat -> chooseStop k (S q)<>CrossOne -> chooseStop k (S q)<>MergeFour -> lastTurn k=S q.
Proof.
 intros K N1 N2. pose proof (measured_pos k (S q)) as P.
 assert (H:5*lin3e699_pin.measured k (S q)<2^pK k<=5*1021*256*1021*lin3e699_pin.measured k (S q)).
 { revert N1 N2. unfold chooseStop. cbv zeta.
   repeat match goal with |- context [(?x <=? ?y)%Z] => destruct (Z.leb_spec x y) end;
    intros N1 N2;try (exfalso;apply N1;reflexivity);try (exfalso;apply N2;reflexivity);lia. }
 apply (turn_band k q K);[lia|rewrite lam2_num;lia].
Qed.
Corollary short_turn k q : (7<=k)%nat -> lin3v04_band.shortBand k (S q) -> lastTurn k=S q.
Proof.
 intros K B. pose proof (lin3v04_band.short_stop _ _ B) as S.
 apply (stop_turn k q K);rewrite S;discriminate.
Qed.
Corollary full_turn k q : (7<=k)%nat -> lin3v04_band.fullBand k (S q) -> lastTurn k=S q.
Proof.
 intros K B. pose proof (lin3v04_band.full_stop _ _ B) as S.
 apply (stop_turn k q K);rewrite S;discriminate.
Qed.
