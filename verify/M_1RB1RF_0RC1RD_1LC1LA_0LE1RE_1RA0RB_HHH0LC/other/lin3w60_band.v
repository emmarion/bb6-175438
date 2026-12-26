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
Section Edges.
Variables a u z A : Z.
Hypothesis Ha : 1024<=a.
Hypothesis Hu : 0<=u<=a.
Hypothesis Hz : 0<=z.
Notation Y := (5*z+2).
Hypothesis HA : 3*A=7680*(a*a*a*Y)+384*(a*a*Y)-16*(a*Y)-96*a-256*u-4*z-60.
Lemma sw_pos : 0<=a*a*a /\ 1048576*a<=a*a*a /\ 1024*(a*Y)<=a*a*Y /\ 1024*(a*a*Y)<=a*a*a*Y /\ Y<=a*Y /\ 0<=a*Y.
Proof.
 assert (H2:1024*a<=a*a) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (H3:1024*(a*a)<=a*(a*a)) by (apply Z.mul_le_mono_nonneg_r;nia).
 assert (H3':a*(a*a)=a*a*a) by ring.
 assert (H5:1024*(a*Y)<=a*(a*Y)) by (apply Z.mul_le_mono_nonneg_r;[apply Z.mul_nonneg_nonneg;lia|lia]).
 assert (H5':a*(a*Y)=a*a*Y) by ring.
 assert (H6:1024*(a*a*Y)<=a*(a*a*Y)) by (apply Z.mul_le_mono_nonneg_r;[apply Z.mul_nonneg_nonneg;[nia|lia]|lia]).
 assert (H6':a*(a*a*Y)=a*a*a*Y) by ring.
 assert (H7:1*Y<=a*Y) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (H8:0<=a*Y) by (apply Z.mul_nonneg_nonneg;lia).
 lia.
Qed.
Lemma edge_sw_hi : 2401*Y<=472*a -> 15*A<=472*(16*(a*a*a*a)).
Proof.
 intro H. destruct sw_pos as (P0 & P1 & P2 & P3 & P4 & P5).
 assert (H1:a*a*a*(2401*Y)<=a*a*a*(472*a)) by (apply Z.mul_le_mono_nonneg_l;[exact P0|lia]).
 replace (a*a*a*(2401*Y)) with (2401*(a*a*a*Y)) in H1 by ring.
 replace (a*a*a*(472*a)) with (472*(a*a*a*a)) in H1 by ring.
 set (q3:=a*a*a*Y) in *. set (q2:=a*a*Y) in *. set (q1:=a*Y) in *.
 set (d4:=a*a*a*a) in *. set (d3:=a*a*a) in *. lia.
Qed.
Lemma edge_sw_lo : 421*a<2399*Y -> 421*(16*(a*a*a*a))<15*A.
Proof.
 intro H. destruct sw_pos as (P0 & P1 & P2 & P3 & P4 & P5).
 assert (H1:a*a*a*(421*a+1)<=a*a*a*(2399*Y)) by (apply Z.mul_le_mono_nonneg_l;[exact P0|lia]).
 replace (a*a*a*(421*a+1)) with (421*(a*a*a*a)+a*a*a) in H1 by ring.
 replace (a*a*a*(2399*Y)) with (2399*(a*a*a*Y)) in H1 by ring.
 set (q3:=a*a*a*Y) in *. set (q2:=a*a*Y) in *. set (q1:=a*Y) in *.
 set (d4:=a*a*a*a) in *. set (d3:=a*a*a) in *. lia.
Qed.
End Edges.
Definition switchFour k q :=
 let x:=1021*256*1021*measured k q in 2401*x<=472*2^pK k /\ 421*2^pK k<2399*x.
Theorem switch_band k : (7<=k)%nat -> switchFour k (lastTurn k) -> lin3w59_read.switchBand k (lastTurn k).
Proof.
 intros K H. unfold lin3w59_read.switchBand. cbv zeta.
 set (q:=lastTurn k) in *.
 pose proof (proj1 (turn_spec k K)). pose proof (mature_room k K).
 set (i:=(20+8*(q+2))%nat). set (t:=(3+2*(q+2))%nat).
 assert (A:largeExp k i t) by (apply current_range;fold q;lia).
 pose proof (four_valid _ _ _ A) as V.
 assert (Ej:(firstIndex false (18+4*q)+6=i+6)%nat) by (unfold i,firstIndex,origin;lia).
 rewrite Ej.
 pose proof (V (i+6)%nat (S (S t)) ltac:(lia)) as G.
 pose proof (valOKh_exp k ltac:(lia) _ _ G) as E.
 assert (Y:Yq k (i+6) (2+S (S t))=1021*256*1021*measured k q).
 { destruct (four_amounts k i t ltac:(lia) A) as (_ & _ & D & _).
   fold (amount k (i+6) (S (S t))). rewrite D.
   assert (U:amount k i t=measured k q) by apply meter_formula.
   rewrite U. reflexivity. }
 destruct (lin3v04_band.deficit_Y k (i+6) (2+S (S t)) ltac:(lia) ltac:(lia) E) as (z & Z0 & U & H3 & ->).
 rewrite Z0 in Y. unfold switchFour in H. cbv zeta in H. fold q in H. rewrite <-Y in H. destruct H as [Hi Lo].
 split.
 - exact (edge_sw_lo _ _ z _ (proj1 (A_big k ltac:(lia))) (u_le k ltac:(lia)) U H3 Lo).
 - exact (edge_sw_hi _ _ z _ (proj1 (A_big k ltac:(lia))) (u_le k ltac:(lia)) U H3 Hi).
Qed.
