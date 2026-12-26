(* lin3ya0_old: THE OLD CHECKERS ARE INSTANCES OF THE ONE BASE CHECKER (stage lin3ya0; by hand over the generated equalities lin3ya0_eq0, lin3ya0_eq1).
   incl_allR9, incl_allL4: a table the old checker accepts is accepted by the new one at 1024 bits: ALL tables, no side condition.
   all_levelR9, all_lineR9, all_levelL4: the old theorems with literally the old statements, proved from the new checker alone (the old soundness theorems are not used). *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require lin3xs6_caps lin3xs3_reg lin3xq3_reg lin3xq9_reg lin3xr3_reg lin3xm9_wide lin3xh0_line lin3x32_frame lin3i22_rear lin3v05_end lin3y04_level lin3xe2_reg.
From L3 Require Import lin3r_rules lin3e221_loop lin3y03_num lin3y03_level lin3xh0_reg lin3ya0_free lin3ya0_eq1.
Local Open Scope nat_scope.
(* 1. an accepted table is below the cap *)
Definition below (n0 z:nat) : Prop := (Z.of_nat (level (S n0))<=1000000)%Z /\ (Z.of_nat z+16<=1000000)%Z.
Lemma below_of n0 z : level (S n0)=z+7 -> (Z.of_nat z+16<=1000000)%Z -> below n0 z.
Proof. intros E H. split;[rewrite E;clear - H;lia|exact H]. Qed.
Lemma size3 n0 z r : lin3y03_level.sizeT (level (S n0)) z r=true -> below n0 z.
Proof. intro H. pose proof (lin3xs6_caps.size3 _ _ _ H) as C. unfold lin3y03_level.sizeT in H. do 7 (apply both in H;destruct H as (H & _)). exact (below_of n0 z (proj1 (Nat.eqb_eq _ _) H) C). Qed.
Lemma size4 n0 z r : lin3y04_level.sizeT (level (S n0)) z r=true -> below n0 z.
Proof. intro H. pose proof (lin3xs6_caps.size4 _ _ _ H) as C. unfold lin3y04_level.sizeT in H. do 7 (apply both in H;destruct H as (H & _)). exact (below_of n0 z (proj1 (Nat.eqb_eq _ _) H) C). Qed.
Lemma sizeU n0 z r : lin3xe2_reg.uniSizeT (level (S n0)) z r=true -> below n0 z.
Proof. intro H. pose proof (lin3xs6_caps.sizeU _ _ _ H) as C. unfold lin3xe2_reg.uniSizeT in H. do 3 (apply both in H;destruct H as (H & _)). exact (below_of n0 z (proj1 (Nat.eqb_eq _ _) H) C). Qed.
Ltac find H := cbv zeta beta in H; lazymatch type of H with
 | lin3y03_level.sizeT (level (S ?n)) ?z ?r=true => exact (size3 n z r H)
 | lin3y04_level.sizeT (level (S ?n)) ?z ?r=true => exact (size4 n z r H)
 | lin3xe2_reg.uniSizeT (level (S ?n)) ?z ?r=true => exact (sizeU n z r H)
 | false=true => discriminate H
 | (if ?b then ?x else false)=true => apply both in H;let A:=fresh "A" in destruct H as (A & H);first [find A|find H]
 | (if ?b then true else ?y)=true => let E:=fresh "E" in destruct b eqn:E;[clear H;find E|clear E;find H]
 | (if ?b then ?x else ?y)=true => destruct b;find H
 | (match ?t with _=>_ end)=true => destruct t;find H
 | lin3xs3_reg.allR9 _ _ _=true => unfold lin3xs3_reg.allR9 in H;find H
 | lin3xq9_reg.foldOver _ _ _ _=true => unfold lin3xq9_reg.foldOver in H;find H
 | lin3xq9_reg.foldWideR _ _ _=true => unfold lin3xq9_reg.foldWideR in H;find H
 | _ => lin3xs6_caps.unf_r H;find H end.
Theorem cap_allR9 n0 z t : lin3xs3_reg.allR9 n0 z t=true -> below n0 z.
Proof. intro H. find H. Qed.
(* 2. inclusion *)
Theorem same_allR9 n0 z t : below n0 z -> @freeR w1024 n0 z t=lin3xs3_reg.allR9 n0 z t.
Proof. intros (A & B). exact (s_xs3_reg_allR9 n0 z t A B). Qed.
Theorem same_allL4 N t : (Z.of_nat (level N)<=1072000000)%Z -> @freeL w1024 N t=lin3xm9_wide.allL4 N t.
Proof. exact (s_xm9_wide_allL4 N t). Qed.
Theorem incl_allR9 n0 z t : lin3xs3_reg.allR9 n0 z t=true -> @freeR w1024 n0 z t=true.
Proof. intro H. rewrite (same_allR9 n0 z t (cap_allR9 n0 z t H)). exact H. Qed.
Theorem incl_allL4 N t : lin3xm9_wide.allL4 N t=true -> @freeL w1024 N t=true.
Proof. intro H. rewrite (same_allL4 N t (lin3xs6_caps.cap_line N t H)). exact H. Qed.
(* 3. the old soundness theorems, same types *)
Theorem all_levelR9 n0 z t (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z) src -> lin3xs3_reg.allR9 n0 z t=true -> level (S n0) mod 4<>0 ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n0) (S z) false (lin3v05_end.Wk (S (S n0)) (S z)) dst.
Proof. intros St En H M. exact (@freeR_reg w1024 n0 z t src St En (incl_allR9 n0 z t H) M). Qed.
Theorem all_lineR9 n0 z t (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z) src -> lin3xs3_reg.allR9 n0 z t=true -> level (S n0) mod 4=0 ->
 exists dst,src -[tm]->+ dst /\ lin3x32_frame.lineEntry (S n0) z dst.
Proof. intros St En H M. exact (@freeR_kid w1024 n0 z t src St En (incl_allR9 n0 z t H) M). Qed.
Theorem all_levelL4 N t (src dst0:Q*tape) : c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lin3x32_frame.lineEntry (N-1) (N-4) dst0 -> lin3xm9_wide.allL4 N t=true ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt N (N-2) false (lin3v05_end.Wk (S N) (N-2)) dst.
Proof. intros St Run En H. exact (@freeL_line w1024 N t src dst0 St Run En (incl_allL4 N t H)). Qed.
(* the three types ARE the old ones: written by Coq from the old theorems *)
Definition type_levelR9 : ltac:(let T:=type of lin3xs3_reg.all_levelR9 in exact T) := all_levelR9.
Definition type_lineR9 : ltac:(let T:=type of lin3xs3_reg.all_lineR9 in exact T) := all_lineR9.
Definition type_levelL4 : ltac:(let T:=type of lin3xm9_wide.all_levelL4 in exact T) := all_levelL4.
