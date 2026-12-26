From L3 Require lin3e134_tok lin3e224_class lin3e308_factor lin3e308_gate lin3e308_test lin3e35_kap lin3e368_origin lin3e525_relay lin3e699_bound lin3e699_guard lin3e699_pin lin3e699_space lin3e701_range lin3e787_stop lin3e83_law lin3e89_climb lin3e89_tokj lin3e92_crossz lin3e92_inv.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e92_crossz lin3e92_inv lin3e308_factor lin3e89_climb lin3e89_tokj lin3e134_tok lin3e35_kap lin3e83_law lin3e224_class lin3e308_gate lin3e308_test lin3e368_origin lin3e525_relay.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque Yq pK P0K lin3e137_cnt.cntA lin3e696_room.lastRoom.
From L3 Require Import lin3e699_guard.
Local Open Scope Z_scope.
Local Opaque lastTurn.
From L3 Require Import lin3e92_inv lin3e308_factor lin3e699_bound lin3e699_space lin3e699_pin lin3e701_range lin3e787_stop.
Local Open Scope Z_scope.
Section Edges.
Variables a u z A : Z.
Hypothesis Ha : 1024<=a.
Hypothesis Hu : 0<=u<=a.
Hypothesis Hz : 0<=z.
Notation Y := (5*z+2).
Hypothesis HA : 3*A=7680*(a*a*a*Y)+384*(a*a*Y)-16*(a*Y)-96*a-256*u-4*z-60.
Let c3 := a*a*a.
Let c4 := a*a*a*a.
Lemma edge_pos : 0<=c3 /\ 1024*c3<=c4 /\ 1024*(a*Y)<=a*a*Y /\ Y<=a*Y /\ 1048576*a<=c3.
Proof.
 unfold c3,c4.
 assert (H2:1024*a<=a*a) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (H3:1024*(a*a)<=a*(a*a)) by (apply Z.mul_le_mono_nonneg_r;nia).
 assert (H3':a*(a*a)=a*a*a) by ring.
 assert (H0:0<=a*a*a) by (rewrite <-H3';lia).
 assert (H4:1024*(a*a*a)<=a*(a*a*a)) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (H4':a*(a*a*a)=a*a*a*a) by ring.
 assert (H5':a*(a*Y)=a*a*Y) by ring.
 assert (H5:1024*(a*Y)<=a*(a*Y)) by (apply Z.mul_le_mono_nonneg_r;[apply Z.mul_nonneg_nonneg;lia|lia]).
 assert (H6:1*Y<=a*Y) by (apply Z.mul_le_mono_nonneg_r;lia).
 lia.
Qed.
Lemma edge_full : 75*Y<11*a -> 15*A<=352*(16*c4).
Proof.
 intro H. destruct edge_pos as (P3 & P4 & P5 & P6 & P7).
 assert (H1:a*a*a*(75*Y+1)<=a*a*a*(11*a)) by (apply Z.mul_le_mono_nonneg_l;[exact P3|lia]).
 assert (H2:a*a*(75*Y)<=a*a*(11*a)) by (apply Z.mul_le_mono_nonneg_l;[apply Z.mul_nonneg_nonneg;lia|lia]).
 assert (H3:0<=a*Y) by (apply Z.mul_nonneg_nonneg;lia).
 unfold c3,c4 in *.
 replace (a*a*a*(75*Y+1)) with (75*(a*a*a*Y)+a*a*a) in H1 by ring.
 replace (a*a*a*(11*a)) with (11*(a*a*a*a)) in H1 by ring.
 replace (a*a*(75*Y)) with (75*(a*a*Y)) in H2 by ring.
 replace (a*a*(11*a)) with (11*(a*a*a)) in H2 by ring.
 set (q3:=a*a*a*Y) in *. set (q2:=a*a*Y) in *. set (q1:=a*Y) in *.
 set (d4:=a*a*a*a) in *. set (d3:=a*a*a) in *. lia.
Qed.
Lemma edge_low : 3*a<20*Y -> 360*(16*c4)<15*A.
Proof.
 intro H. destruct edge_pos as (P3 & P4 & P5 & P6 & P7).
 assert (H1:a*a*a*(3*a+1)<=a*a*a*(20*Y)) by (apply Z.mul_le_mono_nonneg_l;[exact P3|lia]).
 unfold c3,c4 in *.
 replace (a*a*a*(3*a+1)) with (3*(a*a*a*a)+a*a*a) in H1 by ring.
 replace (a*a*a*(20*Y)) with (20*(a*a*a*Y)) in H1 by ring.
 set (q3:=a*a*a*Y) in *. set (q2:=a*a*Y) in *. set (q1:=a*Y) in *.
 set (d4:=a*a*a*a) in *. set (d3:=a*a*a) in *. lia.
Qed.
Lemma edge_high : 601*Y<=103*a -> 15*A<=412*(16*c4).
Proof.
 intro H. destruct edge_pos as (P3 & P4 & P5 & P6 & P7).
 assert (H1:a*a*a*(601*Y)<=a*a*a*(103*a)) by (apply Z.mul_le_mono_nonneg_l;[exact P3|lia]).
 assert (H2:a*a*(601*Y)<=a*a*(103*a)) by (apply Z.mul_le_mono_nonneg_l;[apply Z.mul_nonneg_nonneg;lia|lia]).
 assert (H3:0<=a*Y) by (apply Z.mul_nonneg_nonneg;lia).
 unfold c3,c4 in *.
 replace (a*a*a*(601*Y)) with (601*(a*a*a*Y)) in H1 by ring.
 replace (a*a*a*(103*a)) with (103*(a*a*a*a)) in H1 by ring.
 replace (a*a*(601*Y)) with (601*(a*a*Y)) in H2 by ring.
 replace (a*a*(103*a)) with (103*(a*a*a)) in H2 by ring.
 set (q3:=a*a*a*Y) in *. set (q2:=a*a*Y) in *. set (q1:=a*Y) in *.
 set (d4:=a*a*a*a) in *. set (d3:=a*a*a) in *. lia.
Qed.
End Edges.
Local Transparent pK.
Lemma deficit_Y ka i j : (3<=ka)%nat -> (2<=j)%nat -> expOK i j ->
 exists z, Yq ka i j=5*z+2 /\ 0<=z /\
 let a:=2^pK ka in let Y:=5*z+2 in
 3*deficit ka i j=7680*(a*a*a*Y)+384*(a*a*Y)-16*(a*Y)-96*a-256*uK ka-4*z-60 /\
 4^Z.of_nat (PK ka)=16*(a*a*a*a).
Proof.
 intros K J E. destruct (Yq_form ka i j J E) as (z & Z0 & U).
 exists z. split;[exact Z0|]. split;[exact U|]. cbv zeta.
 pose proof (tok_div3 ka K i j J E) as R.
 rewrite (KR_val ka K), (tokJ_TA ka i j z ltac:(lia) Z0) in R.
 unfold KRv in R. rewrite p2_pow in R. unfold deficit,TA in *.
 assert (P:Z.of_nat (PK ka)=2*pK ka+2) by (unfold PK,pK;lia).
 rewrite P. set (a:=2^pK ka) in *.
 replace (2^(4*pK ka+9)) with (512*(a*a*a*a)) in R.
 2:{ unfold a. replace (4*pK ka+9) with (pK ka+pK ka+pK ka+pK ka+9) by lia.
     rewrite !Z.pow_add_r by (unfold pK;lia). change (2^9) with 512. ring. }
 replace (4^(2*pK ka+2)) with (16*(a*a*a*a)).
 2:{ unfold a. change 4 with (2^2). rewrite <-Z.pow_mul_r by (unfold pK;lia).
     replace (2*(2*pK ka+2)) with (pK ka+pK ka+pK ka+pK ka+4) by lia.
     rewrite !Z.pow_add_r by (unfold pK;lia). change (2^4) with 16. ring. }
 split;[|reflexivity]. lia.
Qed.
Local Opaque pK.
Definition fullBand k q :=
 let x:=1021*measured k q in 75*x<11*2^pK k /\ 2^pK k<=160*x.
Definition shortBand k q :=
 let x:=1021*measured k q in 601*x<=103*2^pK k /\ 3*2^pK k<20*x.
Lemma full_stop k q : fullBand k q -> chooseStop k q=MergeTwo.
Proof.
 unfold fullBand,chooseStop. cbv zeta. intros [A B].
 assert (0<measured k q) by lia.
 repeat match goal with |- context [(?x <=? ?y)%Z] => destruct (Z.leb_spec x y);[lia|] end.
 destruct (Z.leb_spec (2^pK k) (160*1021*measured k q));[reflexivity|lia].
Qed.
Lemma short_stop k q : shortBand k q -> chooseStop k q=MergeTwo.
Proof.
 unfold shortBand,chooseStop. cbv zeta. intros [A B].
 assert (0<measured k q) by lia.
 repeat match goal with |- context [(?x <=? ?y)%Z] => destruct (Z.leb_spec x y);[lia|] end.
 destruct (Z.leb_spec (2^pK k) (160*1021*measured k q));[reflexivity|lia].
Qed.
Lemma pair_two_price k : (7<=k)%nat ->
 let q:=lastTurn k in let j:=firstIndex false (18+4*q) in let d:=(3+2*(q+2))%nat in
 expOK (j+2) (2+S d) /\ Yq k (j+2) (2+S d)=1021*measured k q.
Proof.
 intros K q j d.
 pose proof (proj1 (turn_spec k K)). pose proof (mature_room k K).
 set (i:=(20+8*(q+2))%nat).
 assert (A:largeExp k i d) by (apply current_range;fold q;lia).
 pose proof (four_valid _ _ _ A) as V.
 assert (Ej:(j+2=i+2)%nat) by (unfold j,i,firstIndex,origin;lia).
 rewrite Ej.
 pose proof (V (i+2)%nat (S d) ltac:(lia)) as G.
 split;[exact (valOKh_exp k ltac:(lia) _ _ G)|].
 destruct (four_amounts k i d ltac:(lia) A) as (D & _).
 fold (amount k (i+2) (S d)). rewrite D.
 assert (U:amount k i d=measured k q) by apply meter_formula.
 rewrite U. reflexivity.
Qed.
Theorem full_deficit k : (7<=k)%nat ->
 let q:=lastTurn k in let j:=firstIndex false (18+4*q) in let d:=(3+2*(q+2))%nat in
 fullBand k q -> 15*deficit k (j+2) (2+S d)<=352*4^Z.of_nat (PK k).
Proof.
 intros K q j d [Lo _]. destruct (pair_two_price k K) as [E Y]. fold q j d in E,Y.
 destruct (deficit_Y k (j+2) (2+S d) ltac:(lia) ltac:(lia) E) as (z & Z0 & U & H3 & ->).
 rewrite Z0 in Y. rewrite <-Y in Lo.
 exact (edge_full _ _ z _ (proj1 (A_big k ltac:(lia))) (u_le k ltac:(lia)) U H3 Lo).
Qed.
Theorem short_deficit k : (7<=k)%nat ->
 let q:=lastTurn k in let j:=firstIndex false (18+4*q) in let d:=(3+2*(q+2))%nat in
 shortBand k q ->
 360*4^Z.of_nat (PK k)<15*deficit k (j+2) (2+S d)<=412*4^Z.of_nat (PK k).
Proof.
 intros K q j d [Hi Lo]. destruct (pair_two_price k K) as [E Y]. fold q j d in E,Y.
 destruct (deficit_Y k (j+2) (2+S d) ltac:(lia) ltac:(lia) E) as (z & Z0 & U & H3 & ->).
 rewrite Z0 in Y. rewrite <-Y in Lo,Hi.
 split.
 - exact (edge_low _ _ z _ (proj1 (A_big k ltac:(lia))) (u_le k ltac:(lia)) U H3 Lo).
 - exact (edge_high _ _ z _ (proj1 (A_big k ltac:(lia))) (u_le k ltac:(lia)) U H3 Hi).
Qed.
