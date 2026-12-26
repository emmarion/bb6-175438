From L3 Require lin3e134_tok lin3e224_class lin3e308_factor lin3e308_gate lin3e308_test lin3e368_origin lin3e525_relay lin3e699_bound lin3e699_guard lin3e699_pin lin3e699_space lin3e83_law lin3e92_inv lin3v04_band lin3w59_read.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e92_inv lin3e308_factor lin3e134_tok lin3e83_law lin3e224_class lin3e308_gate lin3e308_test lin3e368_origin lin3e525_relay.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque Yq pK lin3e35_kap.P0K lin3e137_cnt.cntA lin3e696_room.lastRoom.
From L3 Require Import lin3e699_guard.
Local Open Scope Z_scope.
Local Opaque lastTurn.
From L3 Require Import lin3e92_inv lin3e308_factor lin3e699_bound lin3e699_space lin3e699_pin.
Local Open Scope Z_scope.
From L3 Require lin3e224_class lin3e525_relay lin3w60_band lin3v04_band lin3e699_guard lin3e699_bound lin3e699_space lin3e308_gate lin3e308_test lin3e308_factor lin3e134_tok lin3e368_origin lin3xu9_site lin3ya5_price lin3ya5_lift lin3e701_range lin3e35_kap lin3e787_stop lin3e699_pin.
(* lin3ya5_num: THE ONE NUMBER TEST OF THE FOURTH MERGE'S SHORTER CHILD, for every route and both origins.
   quadRange b a Y : a = 2^pK, Y = Yq at the stop's pair; w = 2400*Y/a in 352..480 and (w below sideTop b (460 on K1, 400 on KE) or above 472). *)
Definition quadRange (b:bool) (a Y:Z) : Prop := 11*a<=75*Y /\ 5*Y<a /\ (2401*Y<=lin3ya5_price.sideTop b*a \/ 472*a<2400*Y).
Lemma pow_three p : 0<=p -> 2^p mod 3<>0.
Proof.
 intro H. assert (E:2^p mod 3=1 \/ 2^p mod 3=2); [|clear - E;lia].
 revert p H. apply natlike_ind;[left;reflexivity|]. intros x Hx IH. rewrite Z.pow_succ_r by exact Hx.
 rewrite Z.mul_mod by discriminate. destruct IH as [-> | ->];[right|left];reflexivity.
Qed.
Section Edges.
Variables a u z A : Z.
Hypothesis Ha : 1024<=a.
Hypothesis Hu : 0<=u<=a.
Hypothesis Hz : 0<=z.
Notation Y := (5*z+2).
Hypothesis HA : 3*A=7680*(a*a*a*Y)+384*(a*a*Y)-16*(a*Y)-96*a-256*u-4*z-60.
Lemma edge_below T : 0<=T<=2400 -> 2401*Y<=T*a -> 15*A<T*(16*(a*a*a*a)).
Proof.
 intros HT H. destruct (lin3w60_band.sw_pos a u z A Ha Hu Hz HA) as (P0 & P1 & P2 & P3 & P4 & P5).
 assert (H1:a*a*a*(2401*Y)<=a*a*a*(T*a)) by (apply Z.mul_le_mono_nonneg_l;[exact P0|lia]).
 replace (a*a*a*(2401*Y)) with (2401*(a*a*a*Y)) in H1 by ring.
 replace (a*a*a*(T*a)) with (T*(a*a*a*a)) in H1 by ring.
 replace (T*(16*(a*a*a*a))) with (16*(T*(a*a*a*a))) by ring.
 set (q3:=a*a*a*Y) in *. set (q2:=a*a*Y) in *. set (q1:=a*Y) in *.
 set (d4:=T*(a*a*a*a)) in *. set (d3:=a*a*a) in *. lia.
Qed.
Lemma edge_above T : 0<=T -> T*a<2400*Y -> T*(16*(a*a*a*a))<15*A.
Proof.
 intros HT H. destruct (lin3w60_band.sw_pos a u z A Ha Hu Hz HA) as (P0 & P1 & P2 & P3 & P4 & P5).
 assert (H1:a*a*a*(T*a+1)<=a*a*a*(2400*Y)) by (apply Z.mul_le_mono_nonneg_l;[exact P0|lia]).
 replace (a*a*a*(T*a+1)) with (T*(a*a*a*a)+a*a*a) in H1 by ring.
 replace (a*a*a*(2400*Y)) with (2400*(a*a*a*Y)) in H1 by ring.
 replace (T*(16*(a*a*a*a))) with (16*(T*(a*a*a*a))) by ring.
 set (q3:=a*a*a*Y) in *. set (q2:=a*a*Y) in *. set (q1:=a*Y) in *.
 set (d4:=T*(a*a*a*a)) in *. set (d3:=a*a*a) in *. lia.
Qed.
End Edges.
Local Transparent pK.
(* the test at any pair of exponents, so at both origins *)
Theorem range_side b k i j : (3<=k)%nat -> (2<=j)%nat -> expOK i j -> 15*lin3e701_range.deficit k i j<=480*4^Z.of_nat (lin3e35_kap.PK k) -> 1024<=2^pK k ->
 quadRange b (2^pK k) (Yq k i j) -> lin3ya5_lift.sideBand b (4^Z.of_nat (lin3e35_kap.PK k)) (lin3e701_range.deficit k i j).
Proof.
 intros K J E Top Big (Lo & Hi & Side). destruct (lin3v04_band.deficit_Y k i j K J E) as (z & Z0 & U & H3 & X). cbv zeta in H3.
 rewrite Z0 in Lo,Hi,Side. rewrite X in Top|-*. set (a:=2^pK k) in *.
 pose proof (u_le k K) as Hu. fold a in Hu.
 assert (Lo':11*a<75*(5*z+2)).
 { pose proof (pow_three (pK k) ltac:(unfold pK;lia)) as M. fold a in M. clear - Lo M. assert (11*a<>75*(5*z+2)) by (intro Q;apply M;clear - Q;lia). lia. }
 split;[split;[exact (edge_above a _ z _ Big Hu U H3 352 ltac:(lia) ltac:(clear - Lo';lia))|exact Top]|].
 destruct Side as [S|S];[left;apply (edge_below a _ z _ Big Hu U H3);[unfold lin3ya5_price.sideTop;destruct b;lia|exact S]|right;exact (edge_above a _ z _ Big Hu U H3 472 ltac:(lia) S)].
Qed.
(* the ordinary origin: the test in the measured integer of the date *)
Definition quadDrop (b:bool) k q : Prop := quadRange b (2^pK k) (1021*256*1021*lin3e699_pin.measured k q).
Lemma drop_choose b k q : quadDrop b k q -> lin3e787_stop.chooseStop k q=lin3e787_stop.MergeFour.
Proof.
 intros (Lo & Hi & _). pose proof (Z.pow_pos_nonneg 2 (pK k) ltac:(lia) ltac:(unfold pK;lia)) as A0.
 unfold lin3e787_stop.chooseStop. cbv zeta. assert (0<lin3e699_pin.measured k q) by lia.
 repeat match goal with |- context [(?x <=? ?y)%Z] => destruct (Z.leb_spec x y);[lia|] end. reflexivity.
Qed.
Theorem drop_spec b k : (7<=k)%nat -> let q:=lin3e699_guard.lastTurn k in quadDrop b k q -> lin3e787_stop.stopSpec k (20+8*(q+2)) (3+2*(q+2)) lin3e787_stop.MergeFour.
Proof. intros K q H. rewrite <-(drop_choose b k q H). exact (lin3e787_stop.stop_exact k q K eq_refl). Qed.
Theorem drop_side b k : (7<=k)%nat -> let q:=lin3e699_guard.lastTurn k in let j:=lin3e368_origin.firstIndex false (18+4*q)%nat in quadDrop b k q ->
 lin3ya5_lift.sideBand b (4^Z.of_nat (lin3e35_kap.PK k)) (lin3e701_range.deficit k (j+6) (2+S (S (3+2*(q+2))))).
Proof.
 intros K q j H. pose proof (drop_spec b k K H) as Sp. fold q in Sp.
 pose proof (proj1 (lin3e699_bound.turn_spec k K)) as L. pose proof (lin3e699_space.mature_room k K) as MR.
 assert (Ej:j=(20+8*(q+2))%nat) by (unfold j,lin3e368_origin.firstIndex,lin3e368_origin.origin;lia). rewrite Ej in *. clear Ej j.
 cbv beta iota zeta delta [lin3e787_stop.stopSpec lin3e699_pin.fourthFailure] in Sp. destruct Sp as (_ & _ & _ & En & _).
 assert (LE:lin3e224_class.largeExp k (20+8*(q+2)) (3+2*(q+2))) by (apply lin3e525_relay.current_range;fold q in L;lia).
 pose proof (lin3e308_test.four_valid _ _ _ LE (20+8*(q+2)+6)%nat (S (S (3+2*(q+2)))) ltac:(lia)) as V.
 destruct (lin3e308_factor.four_amounts k _ _ ltac:(lia) LE) as (_ & _ & A6 & _).
 assert (U:lin3e308_gate.amount k (20+8*(q+2)) (3+2*(q+2))=lin3e699_pin.measured k q) by apply lin3e699_guard.meter_formula. rewrite U in A6.
 assert (E:expOK (20+8*(q+2)+6) (2+S (S (3+2*(q+2))))) by (clear - V;red in V;unfold lin3e92_crossz.valOK,expOK in *;lia).
 apply range_side;[lia|lia|exact E| |exact (proj1 (lin3e134_tok.A_big k ltac:(lia)))|].
 - exact (lin3xu9_site.cross_room k _ _ ltac:(lia) E En).
 - unfold lin3e308_gate.amount in A6. rewrite A6. unfold quadDrop in H. exact H.
Qed.
