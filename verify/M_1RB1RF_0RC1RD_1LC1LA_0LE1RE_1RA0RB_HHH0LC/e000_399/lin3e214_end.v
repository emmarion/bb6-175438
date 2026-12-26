From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e82_word lin3e107_cfold lin3e212_edge.
Import ListNotations.
From L3 Require Import lin3e213_contact lin3e213_train lin3e35_kap lin3e36_res lin3e115_entry lin3e212_merge lin3e212_short lin3e213_pair lin3e214_ceiling lin3e104_cst lin3e92_inv lin3e94_reg lin3e126_foldz lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma high ka a v : (3<=ka)%nat -> EntryOKb ka a=true ->
 2*value (sizeM ka) (margin ka a v) < 3*p4 (sizeM ka).
Proof.
 intros K G. destruct (tests _ _ K G) as (_ & _ & _ & B & _).
 set (P:=PK ka) in *. set (r:=remT ka (i6K ka a) 2).
 assert (R:4*r<=4^Z.of_nat P).
 { unfold r,remT. fold P. unfold bandT in B. fold P in B. lia. }
 pose proof (PZ ka K). pose proof (lZ ka K).
 pose proof (ceiling P (szPL ka 0 K) r ltac:(unfold P,PK;lia) R) as L.
 pose proof (base_range (sizeM ka)).
 unfold value,margin,debit. fold P r.
 unfold sizeM in *. unfold P in *. rewrite p4_eq. lia.
Qed.
Lemma scale_square p : (10<=p)%nat ->
 1000*(Z.of_nat p+1)*(Z.of_nat p+1)<=p4 p.
Proof.
 induction p as [|p IH];intro P;[lia|].
 destruct (Nat.eq_dec 10 (S p)) as [E|E].
 - rewrite <-E. vm_compute. discriminate.
 - rewrite fourS,Nat2Z.inj_succ. specialize (IH ltac:(lia)). nia.
Qed.
Lemma p4plus p q : p4 (p+q)=p4 p*p4 q.
Proof. rewrite !p4_eq, Nat2Z.inj_add,Z.pow_add_r by lia. reflexivity. Qed.
Definition toll z := 4*(mdeZ (Z.of_nat z)+1)+32*Z.of_nat z+40.
Definition dvValue z V := -8*V-16+16*p4 z.
Lemma price p q : (10<=p /\ p<=q<=2*p)%nat ->
 toll (p+q)+16<=p4 p /\ p4 p<=p4 (p+q).
Proof.
 intros (A & B). split.
 - pose proof (scale_square _ A). unfold toll,mdeZ. rewrite Nat2Z.inj_add. nia.
 - rewrite !p4_eq. apply Z.pow_le_mono_r;lia.
Qed.
Lemma upper q p d : (10<=p /\ p<=q<=2*p)%nat ->
 2*value q d < 3*p4 q ->
 2*(trainOut q p d+2) <= 3*p4 (p+q).
Proof.
 intros (A & B) H. unfold trainOut.
 pose proof (trv_formula p (value q d)).
 pose proof (scale_square _ A).
 pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 p) ltac:(lia) (Z.lt_le_incl _ _ H)).
 rewrite p4plus. nia.
Qed.
Definition nextV z V y := dvValue z V-Z.of_nat y.
Lemma dvSelect p q V y :
 (10<=p /\ p<=q<=2*p)%nat -> bres V=2%nat ->
 2<=V -> 2*(V+2)<=3*p4 (p+q) -> p4 p<=Z.of_nat y ->
 vendV (KE,[],(p+q)%nat,V) (N.of_nat y) =
 Some (KE,[0%nat],S (p+q),nextV (p+q) V y).
Proof.
 intros A R H U Y. destruct (price _ _ A) as (P & T).
 unfold vendV,lval. rewrite R,nat_N_Z. change (hv []) with 0.
 unfold toll in P. unfold nextV,dvValue.
 repeat match goal with |- context[(?a <=? ?b)%Z] =>
   rewrite (proj2 (Z.leb_le a b) ltac:(lia)) end.
 reflexivity.
Qed.
Local Open Scope nat_scope.
Definition passed q p d B l y r c :=
 let z:=p+q in let V:=trainOut q p d in
 let s:=(KE,[0],S z,nextV z V y) in
 exists W G n, Rep s W G /\
 n+cl KE [0] W+N.to_nat G=B+trainMass p+(10+y) /\
 c=cfgK KE [0] W l n ([S0]^^(N.to_nat G) *> r).
Theorem cross_dv q p d B l y r last :
 10<=p /\ p<=q<=2*p ->
 (2*value q d < 3*p4 q)%Z -> (p4 p<=Z.of_nat y)%Z ->
 tailState q p d B l (endpart y r) last ->
 exists c, last -[tm]->* c /\ passed q p d B l y r c.
Proof.
 intros A H G (R & U & X & n & L & E & M & ->).
 pose proof (upper q p d A H) as T.
 pose proof (dvSelect p q _ _ A R ltac:(pose proof (four_pos 0);lia) T G) as D.
 assert (RX:Rep (KE,[],p+q,trainOut q p d) X 2).
 { split;[intro F;rewrite F in L;cbn in L;lia|]. split;[exact L|].
   split;[reflexivity|]. unfold Eh. change (hv []) with 0%Z. lia. }
 destruct (vendVC_ok _ _ _ D _ _ RX l n r) as (W & J & m & F & P & C).
 rewrite Nat2N.id in P,C. cbn [clS] in C.
 eexists. split;[exact P|]. exists W,J,m. split;[exact F|]. split;[lia|reflexivity].
Qed.
