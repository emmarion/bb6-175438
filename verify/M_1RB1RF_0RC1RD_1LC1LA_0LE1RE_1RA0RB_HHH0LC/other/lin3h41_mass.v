From L3 Require lin3e257_div lin3e271_full lin3e27_geo lin3e288_reserve lin3e34_tr lin3e41_tow lin3e525_tick lin3h32_line lin3h40_route lin3h40_row.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e288_reserve lin3e271_full lin3e34_tr lin3e27_geo lin3e525_tick lin3e257_div lin3h32_line.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
From L3 Require Import lin3h40_route lin3h40_row.
Local Open Scope Z_scope.
Lemma cf_mu l u k : (k<=u)%nat -> cfL l (S u) (S k)=muL l*cfL l u k.
Proof.
 intro H. unfold cfL. replace (S u-S k)%nat with (u-k)%nat by lia. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. ring.
Qed.
Lemma cf_lam l u k : (k<=u)%nat -> cfL l (S u) k=l*cfL l u k.
Proof.
 intro H. unfold cfL. replace (S u-k)%nat with (S (u-k)) by lia. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. ring.
Qed.
Lemma cf_four l u k : (k<=u)%nat -> cfL l (S (S (S (S u)))) (S (S k))=lamNext l*cfL l u k.
Proof.
 intro H. rewrite (cf_mu l (S (S (S u))) (S k)) by lia. rewrite (cf_mu l (S (S u)) k) by lia.
 rewrite (cf_lam l (S u) k) by lia. rewrite (cf_lam l u k) by lia. unfold lamNext.
 generalize (muL l),(cfL l u k). intros m c. ring.
Qed.
Section RowSeq.
Variable e : ldat.
Variable W : Z.
Variable x : nat -> Z.
Variable U : nat.
Local Notation P := (dP e).
Definition qrowR (u:nat) (rs:list Z) (G:N) : lst :=
 let x1:=x (S u) in let x2:=x (S (S u)) in let x3:=x (S (S (S u))) in
 let rs1:=newL P x1 rs in let pa:=lastPaid P x1 rs in
 let rs2:=removelast (newL P x2 rs1) in let pb:=lastPaid P x2 rs1 in
 let rs3:=newL P x3 rs2 in let pc:=lastPaid P x3 rs2 in
 (rs3,sixGap P,Some (train_cost P pb pc),Some (save P G pa pb)).
Definition crsR (u:nat) (rs:list Z) (G:N) : list Z :=
 match qrowR u rs G with (rs3,_,_,_) => removelast (newL P (x (S (S (S (S u))))) rs3) end.
Definition cGR (u:nat) (rs:list Z) (G:N) : N :=
 match qrowR u rs G with
 | (rs3,_,Some g,_) => (Z.to_N (token P (lastPaid P (x (S (S (S (S u))))) rs3) g)-2)%N
 | _ => 0%N end.
Definition cvR (u:nat) (rs:list Z) (G:N) : Z :=
 match qrowR u rs G with
 | (rs3,_,Some g,Some gf) => further P (lastPaid P (x (S (S (S (S u))))) rs3) g gf
 | _ => 0 end.
Definition fullR (u:nat) (rs:list Z) (G:N) : Prop :=
 match qrowR u rs G with
 | (rs3,_,Some g,Some gf) => fullRoute e (x (S (S (S (S u))))) rs3 g gf
 | _ => False end.
Hypothesis HR : rowRoute e W x U.
Fixpoint sttR (m u:nat) (rs:list Z) (G:N) : nat*list Z*N :=
 match m with
 | O => (u,rs,G)
 | S m' => sttR m' (S (S (S (S u)))) (crsR u rs G) (cGR u rs G)
 end.
Definition xinR (u:nat) (rs:list Z) (G:N) (m:nat) : Z :=
 let '(um,rsm,Gm):=sttR m u rs G in cvR (S (S (S (S um)))) (crsR um rsm Gm) (cGR um rsm Gm).
Lemma xinR_S u rs G m : xinR u rs G (S m)=xinR (S (S (S (S u)))) (crsR u rs G) (cGR u rs G) m.
Proof. reflexivity. Qed.
End RowSeq.
