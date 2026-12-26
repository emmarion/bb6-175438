From L3 Require lin3e19_can.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3s7_blk lin3e22_climb.
Import ListNotations.
From L3 Require Import lin3e28_cert lin3e482_checkwin lin3e501_family lin3e501_sheet.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition pattern k h y a b l :=
 (1<=k<=h)%nat /\ (3<=h)%nat /\ linesV h y a b l /\
 sizeV y=h /\ normalV y /\ turnsV y /\ reserveV k h (turned y) /\
 readV k h a /\ readV k h b /\ readV k h l.
Lemma residuesV k h y a b l n :
 pattern k h y a b l ->
 let M:=radix (S (n+h)) in let v:=valueV y n in
 (M-(2*v+2) mod M) mod M=Tv (grow a n) /\
 (4*Tv (grow a n)+8) mod M=Tv (grow b n) /\
 (v+3) mod M=Tv (grow l n) /\ v-1=Tv (grow y n).
Proof.
 intros (_ & _ & H & _ & _ & _ & _ & _ & B & L) M v.
 destruct (lines_ok _ _ _ _ _ n H) as (E & _ & W & G & J).
 pose proof (proj2 (proj2 (read_word _ _ _ n B))) as R.
 pose proof (proj2 (proj2 (read_word _ _ _ n L))) as T.
 fold M v in E,W,G,J,R,T.
 assert (S0:1<=radix (n+k)) by apply lin3e19_can.p4_pos.
 rewrite (N.mod_small _ _ E). rewrite N.mod_small by lia. split;[lia|].
 split;[symmetry;apply (N.mod_unique _ _ 3);lia|].
 rewrite (N.mod_small (v+3) M) by lia. split;[lia|]. unfold v,valueV. lia.
Qed.
Lemma byte189 x : x mod 256=189 -> (x mod 4 =? 3)=false.
Proof.
 intro E. apply N.eqb_neq. pose proof (N.div_mod x 256 ltac:(lia)).
 pose proof (N.div_mod x 4 ltac:(lia)). lia.
Qed.
Lemma withinV q a k m : 8*q+7<=k -> 2*a+k+7<=2*m -> a+4*q+7<=m.
Proof. intros;lia. Qed.
Lemma withinB q a b k m : 8*q+7<=k -> 2*a+k+7<=2*m ->
 4*a+8=b+3*m -> b+8*q+7<=m.
Proof. intros;lia. Qed.
Local Opaque Tv grow valueV.
Theorem window_family k h y a b l n q :
 pattern k h y a b l ->
 N.of_nat (2*(n+k)+(n+h)+2)<=q -> 8*q+7<=radix (n+k) ->
 wquick q (n+k) (n+h) 0 (valueV y n)=true.
Proof.
 intros P Q D. destruct (residuesV _ _ _ _ _ _ n P) as (A & B & L & Y).
 destruct P as (K & H & T & Len & F & R & U & Ha & Hb & Hl).
 destruct (lines_ok _ _ _ _ _ n T) as (_ & E & _ & G4 & _).
 pose proof (byte189 _ E) as J.
 destruct (read_word _ _ _ n Ha) as (A0 & A1 & A2).
 destruct (read_word _ _ _ n Hb) as (B0 & B1 & B2).
 destruct (read_word _ _ _ n Hl) as (L0 & L1 & L2).
 assert (Y0:lowW (Tv (grow y n)) (n+h)=grow y n).
 { assert (length (grow y n)=(n+h)%nat) by (rewrite grow_len,Len;reflexivity).
   rewrite <-H0. apply lowW_Tv. exact (grow_nf _ _ F). }
 assert (G:w3B (4*q) (grow y n)=true).
 { refine (grow_turn y n (4*q) R (proj1 (proj2 U)) _).
   destruct (reserve_word _ _ _ n U) as (X & _ & Z0). rewrite X. clear - Z0 D. lia. }
 clear T. unfold radix in *. unfold wquick. cbv zeta.
 rewrite A,B,J,E,L,Y,A0,B0,L0,Y0,A1,B1,L1,G.
 rewrite !andb_true_iff,!Nat.leb_le,!N.leb_le.
 pose proof (withinV _ _ _ _ D A2) as Ea.
 pose proof (withinB _ _ _ _ _ D A2 G4) as Eb.
 pose proof (withinV _ _ _ _ D L2) as El.
 clear - K H D Q Ea Eb El.
 repeat split;try reflexivity;try assumption;clear - K H;lia.
Qed.
