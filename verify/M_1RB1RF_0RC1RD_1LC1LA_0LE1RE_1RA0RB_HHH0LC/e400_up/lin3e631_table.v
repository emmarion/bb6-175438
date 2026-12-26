From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e213_contact lin3e213_train lin3e214_end lin3e216_room lin3r_round lin3e240_guard.
Import ListNotations.
From L3 Require Import lin3e626_kind lin3e242_limit lin3e249_guard lin3e249_room lin3e77_real lin3e631_shape lin3e631_death lin3e631_price lin3e631_frozen lin3e631_pass lin3e293_walk lin3e292_return lin3e9_inv lin3e9_ret lin3e20_asc lin3b2_rle lin3e25_body lin3d28_dd lin3m2_ahalf lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition sentEven src l Bs s p q :=
 let a:=evenKind s in let e:=evenWidth s p q in
 exists R R0 Us b y, suffix a e=den R 0inf /\ ge2 Us /\ (2<=b)%N /\
 payBand p q y /\ src -[tm]->+ Walk l (Us++Bs) b R0 /\
 gapsR Us ([S0]^^(N.to_nat (b-2)) *> den R0 0inf)=[S0]^^y *> den R 0inf.
Lemma pay_window p q y :
 windowPay p q (Z.of_N y) -> (2<=y)%N /\ payBand p q (N.to_nat (y-2)).
Proof.
 intro A. pose proof (four_pos (p+q)). unfold windowPay,payBand in *. lia.
Qed.
Lemma send_back o e src l Bs s p q a :
 afterWord o e=suffix (evenKind s) (evenWidth s p q) ->
 windowPay p q (Z.of_nat a) ->
 src -[tm]->+ backState o e (ls l (btoks Bs)) a -> sentEven src l Bs s p q.
Proof.
 intros E A U. assert (Y:Z.of_N (N.of_nat a)=Z.of_nat a) by lia. rewrite <-Y in A.
 destruct (pay_window _ _ _ A) as [L V].
 destruct (as_walk o e l Bs (N.of_nat a) L) as (R & R0 & Us & b & F & Ge & B & Run & G).
 rewrite Nat2N.id in Run. rewrite Run in U.
 exists R,R0,Us,b,(N.to_nat (N.of_nat a-2)). rewrite E in F.
 exact (conj F (conj Ge (conj B (conj V (conj U G))))).
Qed.
Theorem even_table s p q D B l Bs :
 evenReady s p q -> (p4 q<=2*D /\ 2*D<3*p4 q)%Z -> ready q D B ->
 (Z.of_nat B<=256*p4 q)%Z ->
 sentEven (point q D B (ls l (btoks Bs)) (suffix s p)) l Bs s p q.
Proof.
 intros [S1 [L U]] [G H] A M.
 destruct s.
 - contradiction.
 - assert (S0:scales4 q (S (S p))) by (unfold scales4;lia).
   rewrite death_markers.
   destruct (run_markers q (S (S p)) D B (ls l (btoks Bs)) (Dd *> 0inf)
      ltac:(lia) ltac:(lia) (conj G H) A) as (c & Run & Tail).
   destruct (death_finish q (S (S p)) D B _ _ ltac:(lia) Tail) as (a & _ & E & V).
   refine (send_back true (3+(S (S p)+q)) _ _ _ _ _ _ a _
      _ (evstep_progress_trans _ _ _ _ Run V)).
   + unfold evenWidth. cbn [evenKind]. replace (p+q+3) with (S (S (S (p+q)))) by lia. reflexivity.
   + rewrite E. exact (D_window _ _ _ _ S0 G H M).
 - assert (S0:scales4 q (S p)) by (unfold scales4;lia).
   destruct (occupied_B q p D B (ls l (btoks Bs)) S0 (conj G H) A) as (a & [E _] & V).
   refine (send_back false (finalSize q (S p)) _ _ _ _ _ _ a _ _ V).
   + unfold evenWidth. cbn [evenKind]. replace (p+q+1) with (S (p+q)) by lia. reflexivity.
   + rewrite E. exact (B_window _ _ _ _ S0 G H M).
 - assert (S0:scales5 q (S p)).
   { split;[unfold scales4;lia|]. pose proof (compare_p4 (5+S p) q ltac:(lia)) as Y.
     rewrite p4plus in Y. change (p4 5) with 1024%Z in Y. exact Y. }
   destruct (occupied_V q p D B (ls l (btoks Bs)) S0 (conj G H) A) as (a & J & E & V).
   assert (F:Fin (WOv (final5 (S p+q)) *> 0inf)).
   { apply Fin_app. exists (@nil run);reflexivity. }
   destruct F as (R & F).
   assert (Y:suffix (evenKind FrozenV) (evenWidth FrozenV p q)=den R 0inf).
   { rewrite <-F. change (final5 (S p+q)) with (S (S (S (p+q)))). rewrite WOv_fzB by lia.
     unfold evenWidth. replace (p+q+1) with (S (p+q)) by lia. reflexivity. }
   exists R,R,(@nil N),a,(N.to_nat (a-2)). split;[exact Y|]. split;[constructor|].
   split;[exact J|]. split.
   + apply (proj2 (pay_window p q a ltac:(rewrite E;exact (V_window _ _ _ _ S0 G H M)))).
   + split;[unfold Walk; rewrite <-F; exact V|reflexivity].
Qed.
