From L3 Require lin3e223_cycle lin3e224_class lin3e308_factor lin3e308_gate lin3e308_test lin3e502_date lin3e525_relay lin3e699_bound lin3e699_guard lin3e699_space lin3e703_open lin3e787_stop.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e223_cycle lin3e224_class lin3e308_gate lin3e308_test lin3e502_date lin3e525_relay lin3e699_guard lin3e699_bound lin3e699_space lin3e308_factor lin3e787_stop lin3e703_open.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e83_law.Yq lin3e83_law.pK lin3e35_kap.P0K lin3e137_cnt.cntA lin3e696_room.lastRoom lastTurn lin3e699_pin.measured.
Lemma previous_gates k q :
 (7<=k)%nat -> lastTurn k=q -> (first_date k<=q)%nat ->
 gates k (20+8*q+8) (S (S (3+2*q))).
Proof.
 intros K <- F. set (q:=lastTurn k) in *.
 destruct (turn_spec k K) as (L & _ & Ok). fold q in L,Ok.
 assert (Q:(1<=q)%nat) by lia.
 pose proof (proj2 (gates_exact k (q-1) K ltac:(lia)) (Ok (q-1)%nat ltac:(lia))) as G.
 replace (20+8*(q-1+2))%nat with (20+8*q+8)%nat in G by lia.
 replace (3+2*(q-1+2))%nat with (S (S (3+2*q))) in G by lia. exact G.
Qed.
Lemma stopping_gates k q :
 (7<=k)%nat -> lastTurn k=q -> chooseStop k q=CrossFour ->
 baseGates k (20+8*(q+2)) (3+2*(q+2)).
Proof.
 intros K L S0. pose proof (stop_exact k q K L) as E. rewrite S0 in E.
 subst q. set (q:=lastTurn k) in *.
 destruct (turn_spec k K) as (Lr & _ & _). fold q in Lr.
 pose proof (mature_room k K).
 set (i:=(20+8*(q+2))%nat) in *. set (t:=(3+2*(q+2))%nat) in *.
 assert (A:largeExp k i t) by (apply current_range;lia).
 pose proof (four_valid _ _ _ A) as V.
 destruct (four_amounts k i t ltac:(lia) A) as (_ & C & _).
 cbv zeta in E. destruct E as (One & Pay & Three & _).
 split;[|exact (conj Pay Three)].
 apply (merge_amount k i t ltac:(lia) (V i t ltac:(lia))).
 apply (crossing_amount k (i+4) (S t) ltac:(lia) (V (i+4)%nat (S t) ltac:(lia))) in Three.
 apply (crossing_amount k i t ltac:(lia) (V i t ltac:(lia))) in One.
 rewrite C in Three. lia.
Qed.
Lemma token_inputs_wide A p L O E b c x G :
 1000000<=A -> 0<=p -> 12*p+4<=4*A -> 3*L=4*A-1 ->
 128*(A*A)<=O<=1024*(A*A) -> O-E=8*L+11*p+42 ->
 0<=b -> 4*b<=A -> 0<=c -> c<=8*A -> 0<=x -> 4*x<=A ->
 G=(128*A+1)*b+O-4+4*c-(24*L-9*p-4)-(8*L-3*p-4) ->
 let w:=A*A in
 -64*w<=128*A*x+E-(G-4)<=64*w /\
 0<=(128*A+1)*x+O-3-(128*A*x+E)+(G-4)<=2048*w /\
 0<=2*p+3<=w.
Proof.
 intros A0 U V L0 B D X Y J K T H Eq w.
 assert (1000000*A<=A*A) by nia.
 pose proof (Z.mul_nonneg_nonneg A b ltac:(lia) X). pose proof (Z.mul_le_mono_nonneg_l _ _ A ltac:(lia) Y).
 pose proof (Z.mul_nonneg_nonneg A x ltac:(lia) T). pose proof (Z.mul_le_mono_nonneg_l _ _ A ltac:(lia) H).
 unfold w. repeat split;lia.
Qed.
Lemma token_res_sum f p A x O E G z :
 f mod 4=0 -> (x+G) mod 4=0 -> O mod 4=2 -> E mod 4=0 ->
 15*(z-4)=22*f^2-120*(p+3)*(f+1)-127-30*f*(128*A*x+E-(G-4))+
 15*((128*A+1)*x+O-3-(128*A*x+E)+(G-4))+5*(2*f+12*p+55) ->
 z mod 4=3.
Proof.
 intros F X U V H.
 assert (E1:f=4*(f/4)) by (pose proof (Z.div_mod f 4 ltac:(lia));lia).
 rewrite E1,Z.mul_add_distr_r,Z.mul_1_l in H.
 pose proof (Z.div_mod (x+G) 4 ltac:(lia)).
 pose proof (Z.div_mod O 4 ltac:(lia)).
 pose proof (Z.div_mod E 4 ltac:(lia)).
 pose proof (Z.div_mod z 4 ltac:(lia)).
 pose proof (Z.mod_pos_bound z 4 ltac:(lia)).
 lia.
Qed.
