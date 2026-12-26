From L3 Require lin3e223_place lin3e229_hit lin3e257_budget lin3e261_pay lin3e280_gap lin3e281_clear lin3e288_reserve lin3e34_tr lin3e38_up lin3e41_cyc lin3e41_tow lin3e42_fast lin3e505_pay lin3e525_tick lin3e526_child lin3e540_touch lin3e544_head lin3e545_layout lin3e551_read.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e229_hit lin3e288_reserve lin3e42_fast lin3e525_tick.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up lin3e257_budget lin3e261_pay lin3e505_pay lin3e223_place lin3e545_layout lin3e544_head lin3e540_touch lin3e526_child lin3e281_clear lin3e280_gap lin3e41_cyc lin3e551_read.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e257_div.token exitPay lin3e257_gate.outR.
Lemma sent_full ka Q rs G g gf t u :
 let P:=upperP ka in let x:=lastPaid P (atDate ka Q) rs in
 6<=ka -> rootShape ka Q (lvOf P (rs,G,Some g,Some gf)::t) ->
 (2*hitValue P x (Z.of_N g)<=5*4^Z.of_nat (2*S P+2))%Z ->
 sent ka Q (lvOf P (rs,G,Some g,Some gf)::t)
   (lvOf P (afterCarry P (atDate ka Q) rs g)::u).
Proof.
 intros P x K H W.
 destruct (root_exit _ _ _ _ _ _ _ K H) as [E B].
 change (x=exitPay ka Q (length rs)) in E.
 unfold sent,afterCarry. rewrite !visible_row,same. fold x. split.
 - rewrite E. reflexivity.
 - intro. exact (rich_return P x g (regA_PL ka 1 ltac:(lia)) (eq_ind_r (fun y=>(0<=y)%Z) B E) W).
Qed.
Lemma sent_rise ka Q P z w :
 6<=ka -> P=upperP ka -> Rise P (atDate ka Q) z w ->
 rootShape ka Q z -> sent ka Q z w.
Proof.
 intros K E A. remember (atDate ka Q) as r eqn:R.
 destruct A as [P r L M V|f r rs G b t H F|f r rs g t H F T|f r rs g gf t u H F T L A];subst r.
 - intros (rs & G & a & b & t & X & _). discriminate.
 - rewrite E. intro I. pose proof (proj1 (root_exit _ _ _ _ _ _ _ K I)) as Y.
   unfold sent,plS. rewrite !visible_row,more. split;[|destruct b;discriminate].
   unfold lastPaid in Y. rewrite Y. reflexivity.
 - rewrite E. intro I. pose proof (proj1 (root_exit _ _ _ _ _ _ _ K I)) as Y.
   unfold sent,mgS. rewrite !visible_row,same. split;[|discriminate].
   unfold lastPaid in Y. rewrite Y. reflexivity.
 - destruct L as ((_ & W & _) & _). rewrite E in W |- *.
   intro I. exact (sent_full _ _ _ _ _ _ _ _ K I W).
Qed.
Lemma sent_charged ka Q d rs G g gf t u :
 let row:lst:=(rs,G,Some g,Some gf) in let r:=atDate ka Q in
 6<=ka -> dP d=upperP ka -> charged d r rs G g gf ->
 rootShape ka Q (lvOf (dP d) row::t) ->
 sent ka Q (lvOf (dP d) row::t) (lvOf (dP d) (empty_row d r row (coin d r row))::u).
Proof.
 intros row r K E ((_ & _ & X) & _ & (_ & W & _) & _) I.
 unfold coin,row. cbn [brief payment]. rewrite <-X.
 unfold empty_row. cbn [rsOf]. rewrite <-X,E in W. rewrite E in I |- *.
 exact (sent_full _ _ _ _ _ _ _ _ K I W).
Qed.
