From L3 Require lin3e510_spans.
From Coq Require Import Arith NArith ZArith Lia Znumtheory.
From L3 Require Import lin3e93_sweep lin3e9_inv lin3e267_law lin3e269_low lin3e269_middle lin3e269_high lin3e508_dist.
Local Notation p4 := lin3e93_sweep.p4.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition wave ka B := (87+30*p4 ka)*B.
Definition fits (i t r:nat) (B:Z) : Prop :=
 (12<=t<=r)%nat /\ 1<=B /\ (p4 t | B) /\ 1048576*B<=p4 r /\ 1048576*Z.of_nat r<=p4 t /\ 1048576*powZ 10 i<=p4 t.
Definition signs (a d g:Z) : Prop := (1<=a<=16 /\ 0<=d<=88 /\ 1<=g<=16) \/ (-10<=a<= -1 /\ -44<=d<=0 /\ -2<=g<= -1).
Lemma p4_split a b : (a<=b)%nat -> p4 b=p4 a*p4 (b-a).
Proof. intro H. rewrite <-quad_plus. f_equal. lia. Qed.
Lemma mZ_p4 j : mZ j=p4 (S j).
Proof. unfold mZ. rewrite p4_eq. reflexivity. Qed.
Lemma ten_nine i : exists z, powZ 10 i=9*z+1.
Proof.
 induction i as [|i [z E]];[exists 0;reflexivity|]. rewrite powZ_S,E. exists (10*z+1). ring.
Qed.
Lemma ten_pos i : 1<=powZ 10 i.
Proof. pose proof (powZ_pos 10 i ltac:(lia)). lia. Qed.
Lemma gap_core N C q m low b : 0<N -> 9*N+C=q*m -> ~(9|C) -> -q<C -> C<=low -> 9*b+low<=q -> 0<q -> b<=N.
Proof.
 intros N0 E D Cl Cu Q Q0.
 assert (M:m<>0).
 { intros ->. apply D. exists (-N). lia. }
 assert (1<=m) by nia. nia.
Qed.
Lemma scaled lo hi a x : lo<=a<=hi -> 0<=x -> lo*x<=a*x<=hi*x.
Proof. intros [A B] X. split;apply Z.mul_le_mono_nonneg_r;assumption. Qed.
Theorem far_clear ka i t r B a d g j :
 (3<=ka)%nat -> (t<=ka)%nat -> fits i t r B -> signs a d g -> ~(3|a) -> (t<=S j)%nat -> (j<=ka+r)%nat ->
 clearance (a*target ka i+d+g*wave ka B) j.
Proof.
 intros K TK (Tr & B1 & [b Eb] & Br & Rt & It) Sg A3 J1 J2 n H. unfold wave in *. rewrite mZ_p4 in *.
 pose proof (target_value ka i K) as TV. change (powZ 4 ka) with (4^Z.of_nat ka) in TV. rewrite <-p4_eq in TV.
 destruct (ten_nine i) as [z Z0]. pose proof (ten_pos i) as T1. set (tau:=powZ 10 i) in *.
 assert (ND:forall w, ~(9 | a*(3880*tau-40)+9*d+9*w)).
 { intros w [y Y]. apply A3. rewrite Z0 in Y. exists (a-(y-d-w-3880*z*a-426*a)). lia. }
 set (N:=n*p4 (S j)-(a*target ka i+d+g*((87+30*p4 ka)*B))) in *.
 assert (N0:0<N) by (unfold N;clear - H;lia).
 enough (E:4*Z.of_nat j+4<=N) by (unfold N in E;clear - E;lia).
 assert (Ra:-10<=a<=16 /\ -2<=g<=16) by (unfold signs in Sg;clear - Sg;lia).
 assert (Sat:-10*tau<=a*tau<=16*tau) by (apply scaled;[exact (proj1 Ra)|clear - T1;lia]).
 assert (SgB:-2*B<=g*B<=16*B) by (apply scaled;[exact (proj2 Ra)|clear - B1;lia]).
 assert (Pos:(a<0 /\ -44<=d<=0 /\ g<0) \/ (0<a /\ 0<=d<=88 /\ 0<g)) by (unfold signs in Sg;clear - Sg;lia).
 assert (Pt:(a<0 /\ a*tau<= -tau /\ -44<=d<=0 /\ g*B<= -B) \/ (0<a /\ tau<=a*tau /\ 0<=d<=88 /\ B<=g*B)).
 { destruct Pos as [(A1 & A2 & A4)|(A1 & A2 & A4)];[left|right].
   - pose proof (scaled (-10) (-1) a tau ltac:(clear - Ra A1;lia) ltac:(clear - T1;lia)) as X1. pose proof (scaled (-2) (-1) g B ltac:(clear - Ra A4;lia) ltac:(clear - B1;lia)) as X2. clear - X1 X2 A1 A2. lia.
   - pose proof (scaled 1 16 a tau ltac:(clear - Ra A1;lia) ltac:(clear - T1;lia)) as X1. pose proof (scaled 1 16 g B ltac:(clear - Ra A4;lia) ltac:(clear - B1;lia)) as X2. clear - X1 X2 A1 A2. lia. }
 destruct (le_dec (S j) (2*r)) as [R|R].
 - set (q:=p4 t) in *.
   pose proof (p4_split t ka TK) as Eu. pose proof (p4_split t (S j) J1) as Ev. fold q in Eu,Ev.
   set (u:=p4 (ka-t)) in *. set (v:=p4 (S j-t)) in *.
   apply (gap_core N (a*(3880*tau-40)+9*d+9*0) q (9*n*v-19200*a*tau*u-9*g*(87+30*p4 ka)*b) (62080*tau+792)).
   + exact N0.
   + unfold N. rewrite Ev,Eb.
     transitivity (9*n*(q*v)-a*(9*target ka i+40)+3880*a*tau-9*(g*((87+30*p4 ka)*(b*q))));[ring|]. rewrite TV.
     replace (tau*(19200*p4 ka+3880)) with (19200*tau*(q*u)+3880*tau) by (rewrite <-Eu;ring). ring.
   + apply ND.
   + clear - Sat It Rt Tr Pt Ra T1. lia.
   + clear - Sat It Rt Tr Pt Ra T1. lia.
   + clear - It Rt R T1 Tr. lia.
   + clear - It T1. lia.
 - set (e:=Nat.min (S j) ka).
   assert (Ee:(r<=e /\ e<=S j /\ e<=ka /\ S j<=2*e+1)%nat) by (unfold e;lia).
   set (q:=p4 e) in *.
   pose proof (p4_split e ka ltac:(lia)) as Eu. pose proof (p4_split e (S j) ltac:(lia)) as Ev. fold q in Eu,Ev.
   set (u:=p4 (ka-e)) in *. set (v:=p4 (S j-e)) in *.
   pose proof (quad_le r e ltac:(lia)) as Q1. pose proof (quad_le t e ltac:(lia)) as Q2. fold q in Q1,Q2.
   pose proof (lin3e510_spans.scale_bound e ltac:(lia)) as Q3. fold q in Q3.
   apply (gap_core N (a*(3880*tau-40)+9*d+9*(87*g*B)) q (9*n*v-19200*a*tau*u-270*g*u*B) (62080*tau+792+12528*B)).
   + exact N0.
   + unfold N. rewrite Ev.
     transitivity (9*n*(q*v)-a*(9*target ka i+40)+3880*a*tau-270*(p4 ka*(g*B)));[ring|]. rewrite TV.
     replace (tau*(19200*p4 ka+3880)) with (19200*tau*(q*u)+3880*tau) by (rewrite <-Eu;ring). rewrite Eu. ring.
   + apply ND.
   + clear - Sat SgB It Rt Tr Pt Ra T1 Q1 Q2 Br B1. lia.
   + clear - Sat SgB It Rt Tr Pt Ra T1 Q1 Q2 Br B1. lia.
   + clear - It Rt Q1 Q2 Q3 T1 Br B1 Ee. lia.
   + clear - It T1 Q2. lia.
Qed.
Lemma low_part ka i t r B a d g j : fits i t r B -> (S j<=t)%nat ->
 clearance (a*target ka i+d) j -> clearance (a*target ka i+d+g*wave ka B) j.
Proof.
 intros (Tr & B1 & [b Eb] & _) J C n H.
 assert (E:exists z,g*wave ka B=z*mZ j).
 { exists (g*(87+30*p4 ka)*b*p4 (t-S j)). unfold wave. rewrite Eb,mZ_p4,(p4_split (S j) t J). ring. }
 destruct E as [z E]. rewrite E in *. specialize (C (n-z)). rewrite Z.mul_sub_distr_r in C. lia.
Qed.
Theorem own_clear ka i t r B a d g j :
 (3<=ka)%nat -> (t<=ka)%nat -> fits i t r B -> signs a d g -> ~(3|a) -> (j<=ka+r)%nat ->
 ((S j<=t)%nat -> clearance (a*target ka i+d) j) ->
 clearance (a*target ka i+d+g*wave ka B) j.
Proof.
 intros K TK F S0 A J L. destruct (le_dec (S j) t) as [X|X].
 - exact (low_part ka i t r B a d g j F X (L X)).
 - exact (far_clear ka i t r B a d g j K TK F S0 A ltac:(lia) J).
Qed.
