From L3 Require lin3e134_tok lin3e224_class lin3e308_factor lin3e308_gate lin3e308_test lin3e35_kap lin3e368_origin lin3e525_relay lin3e699_bound lin3e699_guard lin3e699_pin lin3e699_space lin3e701_range lin3e787_stop lin3e83_law lin3e89_climb lin3e89_tokj lin3e92_crossz lin3e92_inv.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e92_crossz lin3e92_inv lin3e308_factor lin3e89_climb lin3e89_tokj lin3e134_tok lin3e35_kap lin3e83_law lin3e224_class lin3e308_gate lin3e308_test lin3e368_origin lin3e525_relay.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque Yq P0K lin3e137_cnt.cntA lin3e696_room.lastRoom.
From L3 Require Import lin3e699_guard.
Local Open Scope Z_scope.
Local Opaque lastTurn.
From L3 Require Import lin3e92_inv lin3e308_factor lin3e699_bound lin3e699_space lin3e699_pin lin3e701_range lin3e787_stop.
Local Open Scope Z_scope.
From L3 Require Import lin3v04_band lin3xd9_head lin3e774_residue lin3e772_index.
Local Open Scope Z_scope.
From L3 Require Import lin3xt4_mhead.
Local Open Scope Z_scope.
(* lin3xt4_mband: from the ratio to the window of mergeAim, every k.  Upper side: R <= 5 IS the stop CrossTwo (2^pK <= 5*Y is an inequality of integers whose sides differ: 2^pK is a power of two,
   so 2^pK+1 <= 5*Y, and that single unit already pays the lower-order terms: no gap is left below 5).  Lower side: 12001*Y <= 2510*2^pK, i.e. R >= 4.78127 (the scout's edge is 1200/251 = 4.78088). *)
Lemma merge_algW a u z A P : 1024<=a -> 0<=u<=a -> 0<=z -> 0<=P -> 64*P+400<=a*a*a ->
 3*A=7680*(a*a*a*(5*z+2))+384*(a*a*(5*z+2))-16*(a*(5*z+2))-96*a-256*u-4*z-60 ->
 12001*(5*z+2)<=2510*a -> a+1<=5*(5*z+2) ->
 15*A<=502*(16*(a*a*a*a)) /\ 32*(16*(a*a*a*a))+64*P+1000<=A.
Proof.
 intros Ha Hu Hz HP0 HP HA Lo Hi.
 destruct (edge_pos a u z A Ha Hu Hz HA) as (P3 & P4 & P5 & P6 & P7).
 set (Y:=5*z+2) in *.
 assert (H1:a*a*a*(12001*Y)<=a*a*a*(2510*a)) by (apply Z.mul_le_mono_nonneg_l;[exact P3|exact Lo]).
 assert (H2:a*a*(12001*Y)<=a*a*(2510*a)) by (apply Z.mul_le_mono_nonneg_l;[apply Z.mul_nonneg_nonneg;lia|exact Lo]).
 assert (H3:a*a*a*(a+1)<=a*a*a*(5*Y)) by (apply Z.mul_le_mono_nonneg_l;[exact P3|exact Hi]).
 assert (H5:0<=a*Y) by (apply Z.mul_nonneg_nonneg;unfold Y;lia).
 replace (a*a*a*(12001*Y)) with (12001*(a*a*a*Y)) in H1 by ring.
 replace (a*a*a*(2510*a)) with (2510*(a*a*a*a)) in H1 by ring.
 replace (a*a*(12001*Y)) with (12001*(a*a*Y)) in H2 by ring.
 replace (a*a*(2510*a)) with (2510*(a*a*a)) in H2 by ring.
 replace (a*a*a*(a+1)) with (a*a*a*a+a*a*a) in H3 by ring.
 replace (a*a*a*(5*Y)) with (5*(a*a*a*Y)) in H3 by ring.
 assert (Zy:z<=Y) by (unfold Y;lia).
 set (q3:=a*a*a*Y) in *. set (q2:=a*a*Y) in *. set (q1:=a*Y) in *.
 set (d4:=a*a*a*a) in *. set (d3:=a*a*a) in *. clearbody q3 q2 q1 d4 d3 Y. split;lia.
Qed.
Definition wideBandY k Y := 12001*Y<=2510*2^pK k /\ 2^pK k<=5*Y.
Lemma two_five n : forall w, 2^Z.of_nat n<>5*w.
Proof.
 induction n as [|n IH];intros w E.
 - change (2^Z.of_nat 0) with 1 in E. lia.
 - rewrite Nat2Z.inj_succ,Z.pow_succ_r in E by lia. apply (IH (3*w-2^Z.of_nat n)). lia.
Qed.
Lemma band_strict k z : 0<pK k -> 2^pK k<=5*(5*z+2) -> 2^pK k+1<=5*(5*z+2).
Proof. intros K H. pose proof (two_five (Z.to_nat (pK k)) (5*z+2)) as N. rewrite Z2Nat.id in N by lia. lia. Qed.
Lemma size_cube k : 1024<=2^pK k -> 64*Z.of_nat (PK k)+400<=2^pK k*2^pK k*2^pK k.
Proof.
 intro B. assert (E:Z.of_nat (PK k)=2*pK k+2) by (unfold PK,pK;lia).
 assert (Q:0<=pK k) by (unfold pK;lia).
 pose proof (Z.pow_gt_lin_r 2 (pK k) ltac:(lia) Q) as G. rewrite E. set (a:=2^pK k) in *.
 assert (H1:1024*a<=a*a) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (H2:1024*a*a<=a*a*a) by (apply Z.mul_le_mono_nonneg_r;lia). lia.
Qed.
Theorem merge_window_wide k i j : (3<=k)%nat -> (2<=j)%nat -> expOK i j -> wideBandY k (Yq k i j) -> aimWide k (remT k i j).
Proof.
 intros K J E (Lo & Hi).
 destruct (deficit_Y k i j K J E) as (z & U & Z0 & H3 & H4). rewrite U in Lo,Hi.
 assert (P0:0<pK k).
 { destruct (Z_lt_ge_dec 0 (pK k)) as [L|L];[exact L|]. pose proof (proj1 (A_big k K)) as B.
   assert (2^pK k<=2^0) by (apply Z.pow_le_mono_r;lia). change (2^0) with 1 in *. lia. }
 pose proof (band_strict k z P0 Hi) as Hs.
 pose proof (A_big k K) as AB.
 assert (Pb:64*Z.of_nat (PK k)+400<=2^pK k*2^pK k*2^pK k) by (exact (size_cube k (proj1 AB))).
 pose proof (merge_algW _ _ z _ (Z.of_nat (PK k)) (proj1 AB) (u_le k K) Z0 (Nat2Z.is_nonneg _) Pb H3 Lo Hs) as (A & B).
 rewrite <-H4 in A,B. change (deficit k i j) with (chargeAt (PK k) (remT k i j)) in A,B.
 unfold aimWide,mergeAim. unfold scale in *. lia.
Qed.
