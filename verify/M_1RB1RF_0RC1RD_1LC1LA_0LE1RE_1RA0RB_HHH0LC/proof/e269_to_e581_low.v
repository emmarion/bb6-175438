(* 5 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d40_to_r20_jumpc e22_aend_to_aend e267_to_e581_range e27_to_e28_merge e35_to_e36_word e38_to_e772_index.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e269_high.
Import lin3e9_inv lin3e267_law lin3e269_low lin3e269_middle.
Local Open Scope N_scope. Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma powZ_pos b i : 0<b -> 0<powZ b i.
Proof. intro H. apply Z.pow_pos_nonneg;lia. Qed.
Lemma powZ_div b j k : (k<=j)%nat ->
 exists r, powZ b j=r*powZ b k.
Proof.
 intro H. exists (powZ b (j-k)). rewrite <-powZ_plus.
 replace (j-k+k)%nat with j by lia. reflexivity.
Qed.
Lemma wide_base i :
 62080*powZ 10 i+88+36*(4*Z.of_nat i+22)<=powZ 4 (2*i+13).
Proof.
 induction i as [|i E].
 - change (62960<=67108864). lia.
 - replace (2*S i+13)%nat with (S (S (2*i+13))) by lia.
   rewrite !powZ_S. pose proof (powZ_pos 10 i ltac:(lia)). lia.
Qed.
Lemma wide_bound i j : (4*i+20<j)%nat ->
 62080*powZ 10 i+88+36*(Z.of_nat j+1)<=powZ 4 (j-(2*i+8)).
Proof.
 intro H. induction H as [|j H E].
 - replace (S (4*i+20)-(2*i+8))%nat with (2*i+13)%nat by lia.
   pose proof (wide_base i). lia.
 - replace (S j-(2*i+8))%nat with (S (j-(2*i+8))) by lia.
   rewrite powZ_S. pose proof (powZ_pos 10 i ltac:(lia)). lia.
Qed.
Lemma scale_positive u v : 0<v -> 0<u*v -> v<=u*v.
Proof. intros. destruct (Z_lt_ge_dec u 1);nia. Qed.
Local Opaque target powZ.
Lemma wide_clear ka i a d j :
 (3<=ka)%nat -> shape a d -> (4*i+20<j<=ka+2*i+8)%nat ->
 clearance (a*target ka i+d) j.
Proof.
 intros K W [L U] n H.
 set (e:=(j-(2*i+8))%nat).
 destruct (powZ_div 4 ka e ltac:(unfold e;lia)) as [r R].
 destruct (powZ_div 4 (S j) e ltac:(unfold e;lia)) as [q B].
 change (mZ j=q*powZ 4 e) in B.
 pose proof (target_value ka i K) as D.
 set (x:=n*mZ j-(a*target ka i+d)).
 set (t:=9*n*q-19200*a*powZ 10 i*r).
 assert (E:9*x + 3880*a*powZ 10 i-40*a+9*d=t*powZ 4 e).
 { unfold x,t. rewrite B.
   replace ((9*n*q-19200*a*powZ 10 i*r)*powZ 4 e)
    with (9*n*(q*powZ 4 e)-a*(powZ 10 i*(19200*(r*powZ 4 e)+3880))+3880*a*powZ 10 i)
     by ring. rewrite <-R,<-D. ring. }
 pose proof (powZ_pos 10 i ltac:(lia)) as P.
 pose proof (wide_bound i j L) as Y. fold e in Y.
 assert (A:0<t*powZ 4 e /\ t*powZ 4 e<=9*x+62080*powZ 10 i+88).
 { destruct W as [[-> ->]|[[-> ->]|[[-> ->]|[-> ->]]]];unfold x in *;lia. }
 pose proof (scale_positive t _ (powZ_pos 4 e ltac:(lia)) (proj1 A)) as Z0.
 unfold x in *. lia.
Qed.
Theorem all_clear ka i a d j :
 (3<=ka)%nat -> (3<=i)%nat -> shape a d -> (1<=j<=ka+2*i+8)%nat ->
 clearance (a*target ka i+d) j.
Proof.
 intros K I0 W H.
 destruct (le_dec j 56) as [J|J];[exact (low_clear ka i a d j I0 W ltac:(lia))|].
 destruct (le_dec j (4*i+20)) as [B|B].
 - exact (middle_clear ka i a d j K W ltac:(lia)).
 - exact (wide_clear ka i a d j K W ltac:(lia)).
Qed.
End lin3e269_high.

Module lin3e269_upper.
Import lin3b1_jump lin3s7_blk lin3r20_jumpc lin3e35_mwin lin3e15_cross lin3e267_law lin3e269_low lin3e269_high lin3e269_suffix.
Local Open Scope nat_scope. Local Open Scope Z_scope. Local Open Scope N_scope.
Theorem upper_word ka i a d X h :
 (3<=ka)%nat -> (3<=i)%nat -> shape a d ->
 Z.of_N X=(a*target ka i+d)%Z -> (h<=ka+2*i+8)%nat ->
 okb (lowW X h)=true /\
 exists s, okGS (lowW X h)=Some (LpN h,s) /\
   4^N.of_nat (S h) <= 3*s + X + 4*N.of_nat h + 4.
Proof.
 intros K I0 W E L.
 assert (C:forall j,(1<=j<=h)%nat -> clearance (Z.of_N X) j).
 { intros j J. rewrite E. exact (all_clear ka i a d j K I0 W ltac:(lia)). }
 destruct (safe_word X h C) as (s & R & H).
 split.
 - apply (okS_okb _ (LpN h) s). rewrite ordinary_tests by apply NF_lowW. exact R.
 - exists s. split;[exact R|].
   unfold strong in H. rewrite lin3r20_jumpc.lowW_length in H.
   pose proof (Tv_lowW X h).
   pose proof (N.mod_le X (4^N.of_nat (S h)) ltac:(apply N.pow_nonzero;lia)).
   lia.
Qed.
End lin3e269_upper.

Module lin3e270_words.
Import lin3k_phi lin3s7_blk lin3r20_jumpc lin3e9_inv lin3e22_climb.
Local Open Scope nat_scope. Local Open Scope Z_scope. Local Open Scope N_scope.
Lemma full_value X h :
 X mod 4=0 -> X<4^N.of_nat (S h) -> Tv (lowW X h)=X.
Proof.
 intros M U. pose proof (Tv_lowW X h) as T. rewrite M,N.add_0_r,N.mod_small in T by exact U.
 exact T.
Qed.
Lemma end_pair X h :
 (1<=h)%nat -> (X/4) mod 4=2 ->
 exists u, lowW X h=u++[pB].
Proof.
 destruct h as [|h];[lia|]. intros _ R.
 rewrite <-Nat.add_1_r,lowW_app. eexists. f_equal. rewrite lowW_S.
 change (4^N.of_nat 1) with 4. rewrite R. reflexivity.
Qed.
Lemma out_word X h :
 X mod 4=0 -> X<4^N.of_nat (S h) ->
 lowW (4*X+8) (S h)=lowW X h++[pB].
Proof.
 intros M U. set (w:=lowW X h).
 assert (E:Tv (w++[pB])=4*X+8).
 { rewrite lin3s7_blk.Tv_app. unfold w. rewrite full_value by assumption. reflexivity. }
 assert (L:length (w++[pB])=S h).
 { rewrite length_app. unfold w. rewrite lin3r20_jumpc.lowW_length. cbn. lia. }
 rewrite <-E,<-L at 1. apply lowW_Tv. apply Forall_app. split;[apply NF_lowW|repeat constructor].
Qed.
Lemma landing_shape X h :
 (2<=h)%nat -> X mod 4=0 -> (X/4) mod 4=2 -> X<4^N.of_nat (S h) ->
 let u:=firstn (h-1) (lowW X h) in
 skipn (h-1) (lowW X h)=[pB] /\
 u++[pB]=lowW X h /\ u++[pB;pB]=lowW (4*X+8) (S h).
Proof.
 intros H M R B u. unfold u. rewrite out_word by assumption.
 destruct (end_pair X h ltac:(lia) R) as [v E].
 pose proof (lin3r20_jumpc.lowW_length X h) as L.
 rewrite E in L |- *. rewrite length_app in L. cbn [length] in L.
 replace (h-1)%nat with (length v) by lia. rewrite firstn_app,skipn_app,
    firstn_all,skipn_all,Nat.sub_diag. cbn [app firstn skipn]. rewrite app_nil_r,<-app_assoc. repeat split.
Qed.
End lin3e270_words.

Module lin3e270_merge.
Import lin3s7_blk lin3r20_jumpc lin3e28_merge lin3e38_win lin3e267_law lin3e267_small lin3e269_upper lin3e270_range lin3e270_words.
Local Open Scope nat_scope. Local Open Scope Z_scope. Local Open Scope N_scope.
Lemma neg_dm X h : 0<X -> X<4^N.of_nat h ->
 Z.to_N ((-Z.of_N X) mod 4^Z.of_nat (S (S h))) =
  4^N.of_nat (S (S h))-X.
Proof.
 intros L U. set (M:=4^N.of_nat (S (S h))).
 assert (E:(4^Z.of_nat (S (S h)))%Z=Z.of_N M) by (symmetry;apply powN).
 assert (D:X<M) by (unfold M;rewrite !lin3s7_blk.pow4_S;lia).
 rewrite E. replace (-Z.of_N X)%Z with
   (Z.of_N M-Z.of_N X+(-1)*Z.of_N M)%Z by ring.
 rewrite Z_mod_plus_full,Z.mod_small by lia. lia.
Qed.
Lemma merge_word X P h :
 (2<=h)%nat -> (2*h+h+2<=P)%nat -> 8*N.of_nat P+11<=4^N.of_nat h ->
 0<X -> X<4^N.of_nat h -> X mod 4=0 ->
 okb (lowW X (S h))=true -> okb (lowW (4*X) (S h))=true ->
 mwin false P h h (4^N.of_nat (S (S h))-X)=true.
Proof.
 intros H L B U V M O Y.
 set (D:=4^N.of_nat (S (S h))).
 assert (DE:D=16*4^N.of_nat h) by (unfold D;rewrite !lin3s7_blk.pow4_S;lia).
 assert (A:Tv (lowW X (S h))=X) by (apply full_value;[exact M|fold D;lia]).
 assert (A4:Tv (lowW (4*X) (S h))=4*X).
 { apply full_value;[rewrite N.mul_comm;apply N.Div0.mod_mul|fold D;lia]. }
 assert (G:(D-X) mod 4=0).
 { pose proof (N.div_mod X 4 ltac:(lia)) as F. rewrite M in F.
   replace (D-X) with ((4*4^N.of_nat h-X/4)*4) by lia. apply N.Div0.mod_mul. }
 apply (mwinF_word P h h (D-X) (lowW X (S h)) (lowW (4*X) (S h)) H
    (le_n _) L ltac:(lia) G ltac:(lia)).
 - fold D. rewrite A. replace (D-(D-X)) with X by (clear - A4 B D DE G H L U V;lia). apply N.mod_small. clear - B D DE H L V;lia.
 - apply NF_lowW.
 - apply lin3r20_jumpc.lowW_length.
 - exact O.
 - fold D. rewrite A. lia.
 - rewrite A. exact V.
 - rewrite A,A4. reflexivity.
 - apply NF_lowW.
 - rewrite lin3r20_jumpc.lowW_length. lia.
 - exact Y.
Qed.
Local Opaque target sizeAt.
Theorem higher_merge ka i :
 (3<=ka)%nat -> (3<=i)%nat ->
 mwin false (sizeAt ka i) (span ka i) (span ka i) (shortDm ka (span ka i) i)=true.
Proof.
 intros K I0. pose proof (in_range ka i K) as R.
 set (X:=Z.to_N (target ka i)).
 assert (E:Z.of_N X=target ka i) by (unfold X;rewrite Z2N.id;[reflexivity|unfold room in R;lia]).
 destruct (room_nat _ _ _ _ R E) as (L & B & _ & U).
 assert (D:Z.of_N (4*X+20)=(4*target ka i+20)%Z) by lia.
 unfold shortDm. rewrite <-D,neg_dm by lia.
 apply (merge_word (4*X+20) (sizeAt ka i) (span ka i) ltac:(unfold span;lia)
    L B ltac:(lia) U).
 - replace (4*X+20) with ((X+5)*4) by lia. apply N.Div0.mod_mul.
 - exact (proj1 (upper_word ka i 4 20 _ (S (span ka i)) K I0
    (or_intror (or_intror (or_introl (conj eq_refl eq_refl)))) D ltac:(unfold span;lia))).
 - exact (proj1 (upper_word ka i 16 80 (4*(4*X+20)) (S (span ka i)) K I0
    (or_intror (or_intror (or_intror (conj eq_refl eq_refl)))) ltac:(lia) ltac:(unfold span;lia))).
Qed.
End lin3e270_merge.

Module lin3e581_low.
Import lin3e9_inv lin3e267_law lin3e269_low lin3e269_middle lin3e269_high.
Local Open Scope Z_scope.
Definition companion (a d:Z) :=
 (a=5 /\ d=24) \/ (a= -10 /\ d= -40) \/ (a= -10 /\ d= -44).
Lemma target_tail k i : (6<=k)%nat -> (2<=i)%nat ->
 exists q r, target k i=4096*q+r /\
   (r=3512 \/ r=2392 \/ r=3480 \/ r=2072 \/ r=280 \/ r=2840 \/ r=3864 \/ r=1816).
Proof.
 intros K I0. induction I0 as [|i I0 [q [r [E R]]]].
 - destruct (powZ_div 4 k 6 K) as [b B].
   change (powZ 4 6) with 4096 in B.
   pose proof (target_value k 2 ltac:(lia)) as D.
   change (powZ 10 2) with 100 in D.
   exists ((target k 2-3512)/4096),3512. split;[lia|auto].
 - cbn [target]. rewrite E. destruct R as [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]].
   + exists (10*q+8),2392. split;[ring|auto 10].
   + exists (10*q+5),3480. split;[ring|auto 10].
   + exists (10*q+8),2072. split;[ring|auto 10].
   + exists (10*q+5),280. split;[ring|auto 10].
   + exists (10*q+0),2840. split;[ring|auto 10].
   + exists (10*q+6),3864. split;[ring|auto 10].
   + exists (10*q+9),1816. split;[ring|auto 10].
   + exists (10*q+4),1816. split;[ring|auto 10].
Qed.
Local Opaque target.
Lemma small_clear k i a d j :
 (6<=k)%nat -> (2<=i)%nat -> companion a d -> (1<=j<=56)%nat ->
 clearance (a*target k i+d) j.
Proof.
 intros K I0 W [L U] n H.
 destruct (target_tail k i K I0) as [q [r [B R]]].
 destruct (le_dec 5 j) as [J|J].
 - destruct (width_div 5 j J) as [b E]. change (mZ 5) with 4096 in E.
   rewrite E,Z.mul_assoc in H |- *.
   destruct W as [[-> ->]|[[-> ->]|[-> ->]]];destruct R as [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]];lia.
 - assert (j=1%nat \/ j=2%nat \/ j=3%nat \/ j=4%nat) by lia.
   destruct H0 as [-> | [-> | [-> | ->]]];
    [change (mZ 1) with 16 in *|change (mZ 2) with 64 in *|change (mZ 3) with 256 in *|change (mZ 4) with 1024 in *];
    destruct W as [[-> ->]|[[-> ->]|[-> ->]]];destruct R as [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]];lia.
Qed.
End lin3e581_low.
