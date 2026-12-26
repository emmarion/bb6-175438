(* lin3xg8_kern (written by work/lin3xg8/genkern.py): kernels for the vm, each proved EQUAL to Pos.mul for all arguments.
   sq: one addition of the shorter half per bit; ksq d: d levels of p = a 2^m + b, p^2 = a^2 4^m + (a^2+b^2-(a-b)^2) 2^m + b^2; mulK f: products by a fixed f, 6 bits of the other factor at a time.  No axiom, no primitive integer. *)
From Coq Require Import Arith List ZArith NArith Lia.
Local Open Scope positive_scope.
Fixpoint sq (p:positive) : positive := match p with xH => xH | xO q => xO (xO (sq q)) | xI q => xI (xO (Pos.add (sq q) q)) end.
Lemma sq_ok p : sq p=p*p.
Proof. induction p as [q IH|q IH|];cbn [sq];[rewrite IH;lia|rewrite IH;lia|reflexivity]. Qed.
Fixpoint split (m:nat) (p:positive) {struct m} : N*N := match m with O => (N0,Npos p) | S m' => match p with
 | xH => (Npos xH,N0) | xO q => let (l,h):=split m' q in (N.double l,h) | xI q => let (l,h):=split m' q in (N.succ_double l,h) end end.
Fixpoint shl (m:nat) (p:positive) : positive := match m with O => p | S m' => shl m' (xO p) end.
Fixpoint two (m:nat) : positive := match m with O => xH | S m' => xO (two m') end.
Lemma shl_ok m : forall p,shl m p=p*two m.
Proof. induction m as [|m IH];intro p;cbn [shl two];[lia|rewrite IH;lia]. Qed.
Lemma split_ok m : forall p,(Npos p=fst (split m p)+Npos (two m)*snd (split m p))%N.
Proof.
 induction m as [|m IH];intro p;cbn [split two];[cbn [fst snd];lia|].
 destruct p as [q|q|];[pose proof (IH q) as E;destruct (split m q) as (l,h);cbn [fst snd] in *;rewrite ?N.succ_double_spec;lia|
  pose proof (IH q) as E;destruct (split m q) as (l,h);cbn [fst snd] in *;rewrite ?N.double_spec;lia|cbn [fst snd];lia].
Qed.
Fixpoint ksq (d:nat) (p:positive) : positive := match d with O => sq p | S d' =>
 let m:=Nat.div2 (S (Pos.size_nat p)) in
 match split m p with
 | (Npos b,Npos a) => let a2:=ksq d' a in let b2:=ksq d' b in let s:=Pos.add a2 b2 in
   let c:=match Pos.compare a b with Eq => s | Gt => Pos.sub s (ksq d' (Pos.sub a b)) | Lt => Pos.sub s (ksq d' (Pos.sub b a)) end in
   Pos.add b2 (shl m (Pos.add c (shl m a2)))
 | _ => sq p end end.
Lemma cross (a b:positive) : b<a -> a*a+b*b-(a-b)*(a-b)=2*a*b.
Proof.
 intro H. assert (E:a=(a-b)+b) by lia. set (c:=a-b) in *. clearbody c. subst a.
 replace ((c+b)*(c+b)+b*b) with (2*(c+b)*b+c*c) by (apply Pos2Z.inj;rewrite ?Pos2Z.inj_add,?Pos2Z.inj_mul,?Pos2Z.inj_add;ring).
 apply Pos.add_sub.
Qed.
Lemma ksq_ok d : forall p,ksq d p=p*p.
Proof.
 induction d as [|d IH];intro p;cbn [ksq];[apply sq_ok|]. cbv zeta. set (m:=Nat.div2 (S (Pos.size_nat p))). clearbody m.
 pose proof (split_ok m p) as E. destruct (split m p) as (l,h). cbn [fst snd] in E. destruct l as [|b];[apply sq_ok|]. destruct h as [|a];[apply sq_ok|].
 rewrite !shl_ok,!IH. assert (P:p=b+two m*a) by lia. rewrite P. generalize (two m). clear. intro t.
 match goal with |- context[Pos.add ?c (a*a*t)] => assert (C:c=2*a*b) end.
 { destruct (Pos.compare_spec a b) as [Q|Q|Q];[subst b;lia| |apply cross;exact Q]. rewrite (Pos.add_comm (a*a)),(cross b a Q). lia. }
 rewrite C. apply Pos2Z.inj. rewrite ?Pos2Z.inj_add,?Pos2Z.inj_mul,?Pos2Z.inj_add,?Pos2Z.inj_mul,?Pos2Z.inj_add,?Pos2Z.inj_mul. ring.
Qed.
Section Win.
Variables t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 t25 t26 t27 t28 t29 t30 t31 t32 t33 t34 t35 t36 t37 t38 t39 t40 t41 t42 t43 t44 t45 t46 t47 t48 t49 t50 t51 t52 t53 t54 t55 t56 t57 t58 t59 t60 t61 t62 t63 : positive.
Fixpoint mw (y:positive) : positive := match y with
 | xO (xO (xO (xO (xO (xO z))))) => xO (xO (xO (xO (xO (xO (mw z))))))
 | xI (xO (xO (xO (xO (xO z))))) => Pos.add t1 (xO (xO (xO (xO (xO (xO (mw z)))))))
 | xO (xI (xO (xO (xO (xO z))))) => Pos.add t2 (xO (xO (xO (xO (xO (xO (mw z)))))))
 | xI (xI (xO (xO (xO (xO z))))) => Pos.add t3 (xO (xO (xO (xO (xO (xO (mw z)))))))
 | xO (xO (xI (xO (xO (xO z))))) => Pos.add t4 (xO (xO (xO (xO (xO (xO (mw z)))))))
 | xI (xO (xI (xO (xO (xO z))))) => Pos.add t5 (xO (xO (xO (xO (xO (xO (mw z)))))))
 | xO (xI (xI (xO (xO (xO z))))) => Pos.add t6 (xO (xO (xO (xO (xO (xO (mw z)))))))
 | xI (xI (xI (xO (xO (xO z))))) => Pos.add t7 (xO (xO (xO (xO (xO (xO (mw z)))))))
 | xO (xO (xO (xI (xO (xO z))))) => Pos.add t8 (xO (xO (xO (xO (xO (xO (mw z)))))))
 | xI (xO (xO (xI (xO (xO z))))) => Pos.add t9 (xO (xO (xO (xO (xO (xO (mw z)))))))
 | xO (xI (xO (xI (xO (xO z))))) => Pos.add t10 (xO (xO (xO (xO (xO (xO (mw z)))))))
 | xI (xI (xO (xI (xO (xO z))))) => Pos.add t11 (xO (xO (xO (xO (xO (xO (mw z)))))))
 | xO (xO (xI (xI (xO (xO z))))) => Pos.add t12 (xO (xO (xO (xO (xO (xO (mw z)))))))
 | xI (xO (xI (xI (xO (xO z))))) => Pos.add t13 (xO (xO (xO (xO (xO (xO (mw z)))))))
 | xO (xI (xI (xI (xO (xO z))))) => Pos.add t14 (xO (xO (xO (xO (xO (xO (mw z)))))))
 | xI (xI (xI (xI (xO (xO z))))) => Pos.add t15 (xO (xO (xO (xO (xO (xO (mw z)))))))
 | xO (xO (xO (xO (xI (xO z))))) => Pos.add t16 (xO (xO (xO (xO (xO (xO (mw z)))))))
 | xI (xO (xO (xO (xI (xO z))))) => Pos.add t17 (xO (xO (xO (xO (xO (xO (mw z)))))))
 | xO (xI (xO (xO (xI (xO z))))) => Pos.add t18 (xO (xO (xO (xO (xO (xO (mw z)))))))
 | xI (xI (xO (xO (xI (xO z))))) => Pos.add t19 (xO (xO (xO (xO (xO (xO (mw z)))))))
 | xO (xO (xI (xO (xI (xO z))))) => Pos.add t20 (xO (xO (xO (xO (xO (xO (mw z)))))))
 | xI (xO (xI (xO (xI (xO z))))) => Pos.add t21 (xO (xO (xO (xO (xO (xO (mw z)))))))
 | xO (xI (xI (xO (xI (xO z))))) => Pos.add t22 (xO (xO (xO (xO (xO (xO (mw z)))))))
 | xI (xI (xI (xO (xI (xO z))))) => Pos.add t23 (xO (xO (xO (xO (xO (xO (mw z)))))))
 | xO (xO (xO (xI (xI (xO z))))) => Pos.add t24 (xO (xO (xO (xO (xO (xO (mw z)))))))
 | xI (xO (xO (xI (xI (xO z))))) => Pos.add t25 (xO (xO (xO (xO (xO (xO (mw z)))))))
 | xO (xI (xO (xI (xI (xO z))))) => Pos.add t26 (xO (xO (xO (xO (xO (xO (mw z)))))))
 | xI (xI (xO (xI (xI (xO z))))) => Pos.add t27 (xO (xO (xO (xO (xO (xO (mw z)))))))
 | xO (xO (xI (xI (xI (xO z))))) => Pos.add t28 (xO (xO (xO (xO (xO (xO (mw z)))))))
 | xI (xO (xI (xI (xI (xO z))))) => Pos.add t29 (xO (xO (xO (xO (xO (xO (mw z)))))))
 | xO (xI (xI (xI (xI (xO z))))) => Pos.add t30 (xO (xO (xO (xO (xO (xO (mw z)))))))
 | xI (xI (xI (xI (xI (xO z))))) => Pos.add t31 (xO (xO (xO (xO (xO (xO (mw z)))))))
 | xO (xO (xO (xO (xO (xI z))))) => Pos.add t32 (xO (xO (xO (xO (xO (xO (mw z)))))))
 | xI (xO (xO (xO (xO (xI z))))) => Pos.add t33 (xO (xO (xO (xO (xO (xO (mw z)))))))
 | xO (xI (xO (xO (xO (xI z))))) => Pos.add t34 (xO (xO (xO (xO (xO (xO (mw z)))))))
 | xI (xI (xO (xO (xO (xI z))))) => Pos.add t35 (xO (xO (xO (xO (xO (xO (mw z)))))))
 | xO (xO (xI (xO (xO (xI z))))) => Pos.add t36 (xO (xO (xO (xO (xO (xO (mw z)))))))
 | xI (xO (xI (xO (xO (xI z))))) => Pos.add t37 (xO (xO (xO (xO (xO (xO (mw z)))))))
 | xO (xI (xI (xO (xO (xI z))))) => Pos.add t38 (xO (xO (xO (xO (xO (xO (mw z)))))))
 | xI (xI (xI (xO (xO (xI z))))) => Pos.add t39 (xO (xO (xO (xO (xO (xO (mw z)))))))
 | xO (xO (xO (xI (xO (xI z))))) => Pos.add t40 (xO (xO (xO (xO (xO (xO (mw z)))))))
 | xI (xO (xO (xI (xO (xI z))))) => Pos.add t41 (xO (xO (xO (xO (xO (xO (mw z)))))))
 | xO (xI (xO (xI (xO (xI z))))) => Pos.add t42 (xO (xO (xO (xO (xO (xO (mw z)))))))
 | xI (xI (xO (xI (xO (xI z))))) => Pos.add t43 (xO (xO (xO (xO (xO (xO (mw z)))))))
 | xO (xO (xI (xI (xO (xI z))))) => Pos.add t44 (xO (xO (xO (xO (xO (xO (mw z)))))))
 | xI (xO (xI (xI (xO (xI z))))) => Pos.add t45 (xO (xO (xO (xO (xO (xO (mw z)))))))
 | xO (xI (xI (xI (xO (xI z))))) => Pos.add t46 (xO (xO (xO (xO (xO (xO (mw z)))))))
 | xI (xI (xI (xI (xO (xI z))))) => Pos.add t47 (xO (xO (xO (xO (xO (xO (mw z)))))))
 | xO (xO (xO (xO (xI (xI z))))) => Pos.add t48 (xO (xO (xO (xO (xO (xO (mw z)))))))
 | xI (xO (xO (xO (xI (xI z))))) => Pos.add t49 (xO (xO (xO (xO (xO (xO (mw z)))))))
 | xO (xI (xO (xO (xI (xI z))))) => Pos.add t50 (xO (xO (xO (xO (xO (xO (mw z)))))))
 | xI (xI (xO (xO (xI (xI z))))) => Pos.add t51 (xO (xO (xO (xO (xO (xO (mw z)))))))
 | xO (xO (xI (xO (xI (xI z))))) => Pos.add t52 (xO (xO (xO (xO (xO (xO (mw z)))))))
 | xI (xO (xI (xO (xI (xI z))))) => Pos.add t53 (xO (xO (xO (xO (xO (xO (mw z)))))))
 | xO (xI (xI (xO (xI (xI z))))) => Pos.add t54 (xO (xO (xO (xO (xO (xO (mw z)))))))
 | xI (xI (xI (xO (xI (xI z))))) => Pos.add t55 (xO (xO (xO (xO (xO (xO (mw z)))))))
 | xO (xO (xO (xI (xI (xI z))))) => Pos.add t56 (xO (xO (xO (xO (xO (xO (mw z)))))))
 | xI (xO (xO (xI (xI (xI z))))) => Pos.add t57 (xO (xO (xO (xO (xO (xO (mw z)))))))
 | xO (xI (xO (xI (xI (xI z))))) => Pos.add t58 (xO (xO (xO (xO (xO (xO (mw z)))))))
 | xI (xI (xO (xI (xI (xI z))))) => Pos.add t59 (xO (xO (xO (xO (xO (xO (mw z)))))))
 | xO (xO (xI (xI (xI (xI z))))) => Pos.add t60 (xO (xO (xO (xO (xO (xO (mw z)))))))
 | xI (xO (xI (xI (xI (xI z))))) => Pos.add t61 (xO (xO (xO (xO (xO (xO (mw z)))))))
 | xO (xI (xI (xI (xI (xI z))))) => Pos.add t62 (xO (xO (xO (xO (xO (xO (mw z)))))))
 | xI (xI (xI (xI (xI (xI z))))) => Pos.add t63 (xO (xO (xO (xO (xO (xO (mw z)))))))
 | xH => t1
 | xO xH => t2
 | xI xH => t3
 | xO (xO xH) => t4
 | xI (xO xH) => t5
 | xO (xI xH) => t6
 | xI (xI xH) => t7
 | xO (xO (xO xH)) => t8
 | xI (xO (xO xH)) => t9
 | xO (xI (xO xH)) => t10
 | xI (xI (xO xH)) => t11
 | xO (xO (xI xH)) => t12
 | xI (xO (xI xH)) => t13
 | xO (xI (xI xH)) => t14
 | xI (xI (xI xH)) => t15
 | xO (xO (xO (xO xH))) => t16
 | xI (xO (xO (xO xH))) => t17
 | xO (xI (xO (xO xH))) => t18
 | xI (xI (xO (xO xH))) => t19
 | xO (xO (xI (xO xH))) => t20
 | xI (xO (xI (xO xH))) => t21
 | xO (xI (xI (xO xH))) => t22
 | xI (xI (xI (xO xH))) => t23
 | xO (xO (xO (xI xH))) => t24
 | xI (xO (xO (xI xH))) => t25
 | xO (xI (xO (xI xH))) => t26
 | xI (xI (xO (xI xH))) => t27
 | xO (xO (xI (xI xH))) => t28
 | xI (xO (xI (xI xH))) => t29
 | xO (xI (xI (xI xH))) => t30
 | xI (xI (xI (xI xH))) => t31
 | xO (xO (xO (xO (xO xH)))) => t32
 | xI (xO (xO (xO (xO xH)))) => t33
 | xO (xI (xO (xO (xO xH)))) => t34
 | xI (xI (xO (xO (xO xH)))) => t35
 | xO (xO (xI (xO (xO xH)))) => t36
 | xI (xO (xI (xO (xO xH)))) => t37
 | xO (xI (xI (xO (xO xH)))) => t38
 | xI (xI (xI (xO (xO xH)))) => t39
 | xO (xO (xO (xI (xO xH)))) => t40
 | xI (xO (xO (xI (xO xH)))) => t41
 | xO (xI (xO (xI (xO xH)))) => t42
 | xI (xI (xO (xI (xO xH)))) => t43
 | xO (xO (xI (xI (xO xH)))) => t44
 | xI (xO (xI (xI (xO xH)))) => t45
 | xO (xI (xI (xI (xO xH)))) => t46
 | xI (xI (xI (xI (xO xH)))) => t47
 | xO (xO (xO (xO (xI xH)))) => t48
 | xI (xO (xO (xO (xI xH)))) => t49
 | xO (xI (xO (xO (xI xH)))) => t50
 | xI (xI (xO (xO (xI xH)))) => t51
 | xO (xO (xI (xO (xI xH)))) => t52
 | xI (xO (xI (xO (xI xH)))) => t53
 | xO (xI (xI (xO (xI xH)))) => t54
 | xI (xI (xI (xO (xI xH)))) => t55
 | xO (xO (xO (xI (xI xH)))) => t56
 | xI (xO (xO (xI (xI xH)))) => t57
 | xO (xI (xO (xI (xI xH)))) => t58
 | xI (xI (xO (xI (xI xH)))) => t59
 | xO (xO (xI (xI (xI xH)))) => t60
 | xI (xO (xI (xI (xI xH)))) => t61
 | xO (xI (xI (xI (xI xH)))) => t62
 | xI (xI (xI (xI (xI xH)))) => t63
 end.
Variable f : positive.
Hypothesis H1 : t1=(1*f)%positive.
Hypothesis H2 : t2=(2*f)%positive.
Hypothesis H3 : t3=(3*f)%positive.
Hypothesis H4 : t4=(4*f)%positive.
Hypothesis H5 : t5=(5*f)%positive.
Hypothesis H6 : t6=(6*f)%positive.
Hypothesis H7 : t7=(7*f)%positive.
Hypothesis H8 : t8=(8*f)%positive.
Hypothesis H9 : t9=(9*f)%positive.
Hypothesis H10 : t10=(10*f)%positive.
Hypothesis H11 : t11=(11*f)%positive.
Hypothesis H12 : t12=(12*f)%positive.
Hypothesis H13 : t13=(13*f)%positive.
Hypothesis H14 : t14=(14*f)%positive.
Hypothesis H15 : t15=(15*f)%positive.
Hypothesis H16 : t16=(16*f)%positive.
Hypothesis H17 : t17=(17*f)%positive.
Hypothesis H18 : t18=(18*f)%positive.
Hypothesis H19 : t19=(19*f)%positive.
Hypothesis H20 : t20=(20*f)%positive.
Hypothesis H21 : t21=(21*f)%positive.
Hypothesis H22 : t22=(22*f)%positive.
Hypothesis H23 : t23=(23*f)%positive.
Hypothesis H24 : t24=(24*f)%positive.
Hypothesis H25 : t25=(25*f)%positive.
Hypothesis H26 : t26=(26*f)%positive.
Hypothesis H27 : t27=(27*f)%positive.
Hypothesis H28 : t28=(28*f)%positive.
Hypothesis H29 : t29=(29*f)%positive.
Hypothesis H30 : t30=(30*f)%positive.
Hypothesis H31 : t31=(31*f)%positive.
Hypothesis H32 : t32=(32*f)%positive.
Hypothesis H33 : t33=(33*f)%positive.
Hypothesis H34 : t34=(34*f)%positive.
Hypothesis H35 : t35=(35*f)%positive.
Hypothesis H36 : t36=(36*f)%positive.
Hypothesis H37 : t37=(37*f)%positive.
Hypothesis H38 : t38=(38*f)%positive.
Hypothesis H39 : t39=(39*f)%positive.
Hypothesis H40 : t40=(40*f)%positive.
Hypothesis H41 : t41=(41*f)%positive.
Hypothesis H42 : t42=(42*f)%positive.
Hypothesis H43 : t43=(43*f)%positive.
Hypothesis H44 : t44=(44*f)%positive.
Hypothesis H45 : t45=(45*f)%positive.
Hypothesis H46 : t46=(46*f)%positive.
Hypothesis H47 : t47=(47*f)%positive.
Hypothesis H48 : t48=(48*f)%positive.
Hypothesis H49 : t49=(49*f)%positive.
Hypothesis H50 : t50=(50*f)%positive.
Hypothesis H51 : t51=(51*f)%positive.
Hypothesis H52 : t52=(52*f)%positive.
Hypothesis H53 : t53=(53*f)%positive.
Hypothesis H54 : t54=(54*f)%positive.
Hypothesis H55 : t55=(55*f)%positive.
Hypothesis H56 : t56=(56*f)%positive.
Hypothesis H57 : t57=(57*f)%positive.
Hypothesis H58 : t58=(58*f)%positive.
Hypothesis H59 : t59=(59*f)%positive.
Hypothesis H60 : t60=(60*f)%positive.
Hypothesis H61 : t61=(61*f)%positive.
Hypothesis H62 : t62=(62*f)%positive.
Hypothesis H63 : t63=(63*f)%positive.
Lemma mw_ok : forall y,mw y=(f*y)%positive.
Proof.
 fix IH 1. intro y.
 do 6 (try destruct y as [y|y|]);cbn [mw];try rewrite IH;try first [rewrite H1|rewrite H2|rewrite H3|rewrite H4|rewrite H5|rewrite H6|rewrite H7|rewrite H8|rewrite H9|rewrite H10|rewrite H11|rewrite H12|rewrite H13|rewrite H14|rewrite H15|rewrite H16|rewrite H17|rewrite H18|rewrite H19|rewrite H20|rewrite H21|rewrite H22|rewrite H23|rewrite H24|rewrite H25|rewrite H26|rewrite H27|rewrite H28|rewrite H29|rewrite H30|rewrite H31|rewrite H32|rewrite H33|rewrite H34|rewrite H35|rewrite H36|rewrite H37|rewrite H38|rewrite H39|rewrite H40|rewrite H41|rewrite H42|rewrite H43|rewrite H44|rewrite H45|rewrite H46|rewrite H47|rewrite H48|rewrite H49|rewrite H50|rewrite H51|rewrite H52|rewrite H53|rewrite H54|rewrite H55|rewrite H56|rewrite H57|rewrite H58|rewrite H59|rewrite H60|rewrite H61|rewrite H62|rewrite H63];clear;lia.
Qed.
End Win.
Definition mulK (f:positive) : positive -> positive :=
 let t1:=f in let t2:=xO t1 in let t3:=Pos.add f t2 in let t4:=xO t2 in let t5:=Pos.add f t4 in let t6:=xO t3 in let t7:=Pos.add f t6 in 
 let t8:=xO t4 in let t9:=Pos.add f t8 in let t10:=xO t5 in let t11:=Pos.add f t10 in let t12:=xO t6 in let t13:=Pos.add f t12 in let t14:=xO t7 in let t15:=Pos.add f t14 in 
 let t16:=xO t8 in let t17:=Pos.add f t16 in let t18:=xO t9 in let t19:=Pos.add f t18 in let t20:=xO t10 in let t21:=Pos.add f t20 in let t22:=xO t11 in let t23:=Pos.add f t22 in 
 let t24:=xO t12 in let t25:=Pos.add f t24 in let t26:=xO t13 in let t27:=Pos.add f t26 in let t28:=xO t14 in let t29:=Pos.add f t28 in let t30:=xO t15 in let t31:=Pos.add f t30 in 
 let t32:=xO t16 in let t33:=Pos.add f t32 in let t34:=xO t17 in let t35:=Pos.add f t34 in let t36:=xO t18 in let t37:=Pos.add f t36 in let t38:=xO t19 in let t39:=Pos.add f t38 in 
 let t40:=xO t20 in let t41:=Pos.add f t40 in let t42:=xO t21 in let t43:=Pos.add f t42 in let t44:=xO t22 in let t45:=Pos.add f t44 in let t46:=xO t23 in let t47:=Pos.add f t46 in 
 let t48:=xO t24 in let t49:=Pos.add f t48 in let t50:=xO t25 in let t51:=Pos.add f t50 in let t52:=xO t26 in let t53:=Pos.add f t52 in let t54:=xO t27 in let t55:=Pos.add f t54 in 
 let t56:=xO t28 in let t57:=Pos.add f t56 in let t58:=xO t29 in let t59:=Pos.add f t58 in let t60:=xO t30 in let t61:=Pos.add f t60 in let t62:=xO t31 in let t63:=Pos.add f t62 in 
 
 mw t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 t25 t26 t27 t28 t29 t30 t31 t32 t33 t34 t35 t36 t37 t38 t39 t40 t41 t42 t43 t44 t45 t46 t47 t48 t49 t50 t51 t52 t53 t54 t55 t56 t57 t58 t59 t60 t61 t62 t63.
Lemma mulK_ok f y : mulK f y=(f*y)%positive.
Proof. unfold mulK. cbv zeta. apply mw_ok;clear;lia. Qed.

