From L3 Require lin3e134_tok lin3e224_class lin3e308_factor lin3e308_gate lin3e308_test lin3e368_origin lin3e525_relay lin3e699_bound lin3e699_guard lin3e699_pin lin3e699_space lin3e83_law lin3e92_inv lin3v04_band lin3w59_read.
From Coq Require Import List Arith ZArith Lia.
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
From L3 Require lin3ya5_num lin3xw2_lift lin3xw2_room lin3e123_tg lin3e774_residue lin3e93_sweep.
(* lin3xw2_num: THE NUMBER TEST OF THE FOURTH MERGE'S SHORTER CHILD WITH THE LADDER.
   rungRange b a Y : a = 2^pK, Y = Yq at the stop's pair, w = 2400*Y/a, side b, r = 1024 - 32 w / 15 = the cells behind the short word over X^2.
     w in 352..480 and one of: w < 460 (K1) / 400 (KE); w > 472; r between two neighbouring cuts of lin3xw2_room.rungCuts (in sixteenths of U), a fiftieth inside.
   Not covered: r within 1/50 of a cut, and r above 42 5/8 U: in w  KE 400..400.09, K1 460..460.03 and 0.02 around each cut. *)
Definition rungRange (b:bool) (a Y:Z) : Prop := 11*a<=75*Y /\ 5*Y<a /\ (49154400*Y<=20480*lin3ya5_price.sideTop b*a \/ 472*a<2400*Y \/
 exists lo hi,In (lo,hi) lin3xw2_room.rungCuts /\ (409600-25*hi*lin3xw2_room.unitB b+8)*a<=2048000*Y<=(409600-25*lo*lin3xw2_room.unitB b-8)*a).
Local Transparent pK lin3e35_kap.P0K.
Lemma scale_a ka : (3<=ka)%nat -> 1048576<=2^pK ka.
Proof. intro K. change 1048576 with (2^20). apply Z.pow_le_mono_r;[lia|]. pose proof (lin3e134_tok.p_big ka K). lia. Qed.
Lemma scale_P ka : (3<=ka)%nat -> 1000000*Z.of_nat (lin3e35_kap.PK ka)<=lin3e774_residue.scale (lin3e35_kap.PK ka).
Proof.
 intro K. unfold lin3e774_residue.scale. pose proof (lin3e134_tok.p_big ka K) as Pb.
 assert (Big:(100<=lin3e35_kap.PK ka)%nat) by (unfold lin3e35_kap.PK;unfold pK,lin3e35_kap.P0K in *;lia).
 pose proof (lin3e123_tg.pow4_grow (lin3e35_kap.PK ka) ltac:(lia)) as Gw. rewrite lin3e93_sweep.p4_eq in Gw. set (P:=Z.of_nat (lin3e35_kap.PK ka)) in *. assert (P0:0<=P) by (unfold P;lia). clearbody P.
 assert (F:(P+2)*1<=(P+2)^4).
 { replace ((P+2)^4) with ((P+2)*((P+2)*(P+2)*(P+2))) by ring. apply Z.mul_le_mono_nonneg_l;[lia|]. apply Z.lt_pred_le. apply Z.mul_pos_pos;[apply Z.mul_pos_pos|];lia. }
 change (2^43) with 8796093022208 in Gw. lia.
Qed.
Local Opaque pK lin3e35_kap.P0K.
Lemma pow_three p : 0<=p -> 2^p mod 3<>0.
Proof.
 intro H. assert (E:2^p mod 3=1 \/ 2^p mod 3=2); [|clear - E;lia].
 revert p H. apply natlike_ind;[left;reflexivity|]. intros x Hx IH. rewrite Z.pow_succ_r by exact Hx.
 rewrite Z.mul_mod by discriminate. destruct IH as [-> | ->];[right|left];reflexivity.
Qed.
Section Edges.
Variables a u z A : Z.
Hypothesis Ha : 1048576<=a.
Hypothesis Hu : 0<=u<=a.
Hypothesis Hz : 0<=z.
Notation Y := (5*z+2).
Hypothesis HA : 3*A=7680*(a*a*a*Y)+384*(a*a*Y)-16*(a*Y)-96*a-256*u-4*z-60.
Hypothesis HY : 5*Y<a.
(* the deficit is 2560 a^3 Y up to a^3 *)
Lemma edge_near : 2560*(a*a*a*Y)-a*a*a<=A<=2560*(a*a*a*Y)+26*(a*a*a).
Proof.
 assert (P2:0<=a*a) by (apply Z.mul_nonneg_nonneg;lia).
 assert (Q1:a*1048576<=a*a) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (Q2:a*a*1048576<=a*a*a) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (H1:a*a*(5*Y)<=a*a*a) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (H2:a*(5*Y)<=a*a) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (H3:0<=a*a*Y) by (apply Z.mul_nonneg_nonneg;lia). assert (H4:0<=a*Y) by (apply Z.mul_nonneg_nonneg;lia).
 replace (a*a*(5*Y)) with (5*(a*a*Y)) in H1 by ring. replace (a*(5*Y)) with (5*(a*Y)) in H2 by ring. lia.
Qed.
Lemma edge_up m T : 0<=m -> m*Y<=T*a -> m*(a*a*a*Y)<=T*(a*a*a*a).
Proof. intros M H. assert (P3:0<=a*a*a) by (repeat apply Z.mul_nonneg_nonneg;lia). replace (m*(a*a*a*Y)) with (a*a*a*(m*Y)) by ring. replace (T*(a*a*a*a)) with (a*a*a*(T*a)) by ring. apply Z.mul_le_mono_nonneg_l;assumption. Qed.
Lemma edge_dn m T : T*a<=m*Y -> T*(a*a*a*a)<=m*(a*a*a*Y).
Proof. intros H. assert (P3:0<=a*a*a) by (repeat apply Z.mul_nonneg_nonneg;lia). replace (m*(a*a*a*Y)) with (a*a*a*(m*Y)) by ring. replace (T*(a*a*a*a)) with (a*a*a*(T*a)) by ring. apply Z.mul_le_mono_nonneg_l;assumption. Qed.
Lemma edge_big : 0<a*a*a /\ 1048576*(a*a*a)<=a*a*a*a.
Proof. assert (P3:0<a*a*a) by (repeat apply Z.mul_pos_pos;lia). split;[exact P3|]. rewrite Z.mul_comm. apply Z.mul_le_mono_nonneg_l;lia. Qed.
Lemma edge_below T : 0<T -> 49154400*Y<=20480*T*a -> 15*A<T*(16*(a*a*a*a)).
Proof. intros T0 H. pose proof edge_near as (_ & N). destruct edge_big as (B0 & B1). apply edge_up in H;[|lia].
 assert (B2:a*a*a*a<=T*(a*a*a*a)) by (rewrite <-(Z.mul_1_l (a*a*a*a)) at 1;apply Z.mul_le_mono_nonneg_r;lia).
 replace (20480*T*(a*a*a*a)) with (20480*(T*(a*a*a*a))) in H by ring. replace (T*(16*(a*a*a*a))) with (16*(T*(a*a*a*a))) by ring. lia. Qed.
Lemma edge_above T : T*a+1<=2400*Y -> 15*(2560*(a*a*a*Y))-T*(16*(a*a*a*a))>=16*(a*a*a).
Proof. intro H. destruct edge_big as (B0 & _). assert (M:a*a*a*(T*a+1)<=a*a*a*(2400*Y)) by (apply Z.mul_le_mono_nonneg_l;lia).
 replace (a*a*a*(T*a+1)) with (T*(a*a*a*a)+a*a*a) in M by ring. replace (a*a*a*(2400*Y)) with (2400*(a*a*a*Y)) in M by ring. replace (T*(16*(a*a*a*a))) with (16*(T*(a*a*a*a))) by ring. lia. Qed.
Lemma edge_rung L H : (L+8)*a<=2048000*Y<=(H-8)*a -> (L+7)*(16*(a*a*a*a))<=12800*A<=(H-7)*(16*(a*a*a*a)).
Proof. intros (H1 & H2). pose proof edge_near as (N1 & N2). destruct edge_big as (B0 & B1). apply edge_dn in H1. apply edge_up in H2;[|lia].
 rewrite Z.mul_add_distr_r in H1|-*. rewrite Z.mul_sub_distr_r in H2|-*. replace (L*(16*(a*a*a*a))) with (16*(L*(a*a*a*a))) by ring. replace (H*(16*(a*a*a*a))) with (16*(H*(a*a*a*a))) by ring. lia. Qed.
End Edges.
Local Transparent pK.
Theorem range_side b k i j : (3<=k)%nat -> (2<=j)%nat -> expOK i j -> 15*lin3e701_range.deficit k i j<=480*4^Z.of_nat (lin3e35_kap.PK k) -> 1048576<=2^pK k ->
 rungRange b (2^pK k) (Yq k i j) -> lin3xw2_lift.bandAny b (4^Z.of_nat (lin3e35_kap.PK k)) (lin3e701_range.deficit k i j).
Proof.
 intros K J E Top Big (Lo & Hi & Side).
 destruct (lin3v04_band.deficit_Y k i j K J E) as (z & Z0 & U & H3 & X). cbv zeta in H3.
 rewrite Z0 in Lo,Hi,Side. rewrite X in Top|-*. set (a:=2^pK k) in *.
 pose proof (u_le k K) as Hu. fold a in Hu.
 assert (Lo':11*a<75*(5*z+2)).
 { pose proof (pow_three (pK k) ltac:(unfold pK;lia)) as M. fold a in M. clear - Lo M. assert (11*a<>75*(5*z+2)) by (intro Q;apply M;clear - Q;lia). lia. }
 set (A:=lin3e701_range.deficit k i j) in *.
 assert (Big2:1024<=a) by lia.
 assert (Bt:352*(16*(a*a*a*a))<15*A) by (exact (lin3ya5_num.edge_above a _ z _ Big2 Hu U H3 352 ltac:(lia) ltac:(clear - Lo';lia))).
 destruct Side as [S|[S|(lo & hi & I & S)]].
 - left. split;[exact (conj Bt Top)|]. left. apply (edge_below a _ z _ Big Hu U H3 Hi);[unfold lin3ya5_price.sideTop;destruct b;lia|exact S].
 - left. split;[exact (conj Bt Top)|]. right. exact (lin3ya5_num.edge_above a _ z _ Big2 Hu U H3 472 ltac:(lia) S).
 - destruct (Z_lt_le_dec (472*(16*(a*a*a*a))) (15*A)) as [G|G];[left;exact (conj (conj Bt Top) (or_intror G))|].
   pose proof (edge_rung a _ z _ Big Hu U H3 Hi _ _ S) as R.
   right. split;[split;[|exact G]|exists lo;exists hi;split;[exact I|exact R]].
   destruct R as (R & _). assert (B4:0<a*a*a*a) by (repeat apply Z.mul_pos_pos;lia).
   assert (Hh:0<=25*hi*lin3xw2_room.unitB b<=68200).
   { clear - I. cbn [In lin3xw2_room.rungCuts] in I. unfold lin3xw2_room.unitB. repeat destruct I as [I|I];try (injection I as <- <-;destruct b;lia). destruct I. }
   assert (M:341407*(16*(a*a*a*a))<=(409600-25*hi*lin3xw2_room.unitB b+7)*(16*(a*a*a*a))) by (apply Z.mul_le_mono_nonneg_r;lia). lia.
Qed.
(* the ordinary origin: the test in the measured integer of the date *)
Definition rungDrop (b:bool) k q : Prop := rungRange b (2^pK k) (1021*256*1021*lin3e699_pin.measured k q).
Lemma drop_choose b k q : rungDrop b k q -> lin3e787_stop.chooseStop k q=lin3e787_stop.MergeFour.
Proof.
 intros (Lo & Hi & _). pose proof (Z.pow_pos_nonneg 2 (pK k) ltac:(lia) ltac:(unfold pK;lia)) as A0.
 unfold lin3e787_stop.chooseStop. cbv zeta. assert (0<lin3e699_pin.measured k q) by lia.
 repeat match goal with |- context [(?x <=? ?y)%Z] => destruct (Z.leb_spec x y);[lia|] end. reflexivity.
Qed.
Theorem drop_spec b k : (7<=k)%nat -> let q:=lin3e699_guard.lastTurn k in rungDrop b k q -> lin3e787_stop.stopSpec k (20+8*(q+2)) (3+2*(q+2)) lin3e787_stop.MergeFour.
Proof. intros K q H. rewrite <-(drop_choose b k q H). exact (lin3e787_stop.stop_exact k q K eq_refl). Qed.
Theorem drop_side b k : (7<=k)%nat -> let q:=lin3e699_guard.lastTurn k in let j:=lin3e368_origin.firstIndex false (18+4*q)%nat in rungDrop b k q ->
 lin3xw2_lift.bandAny b (4^Z.of_nat (lin3e35_kap.PK k)) (lin3e701_range.deficit k (j+6) (2+S (S (3+2*(q+2))))).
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
 apply range_side;[lia|lia|exact E| |exact (scale_a k ltac:(lia))|].
 - exact (lin3xu9_site.cross_room k _ _ ltac:(lia) E En).
 - unfold lin3e308_gate.amount in A6. rewrite A6. unfold rungDrop in H. exact H.
Qed.
