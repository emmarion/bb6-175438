From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3r20_jumpc lin3s7_blk.
From Coq Require Import List Arith Lia NArith ZArith Bool Znumtheory.
Import ListNotations.
From L3 Require Import lin3e15_cross lin3e17_abs lin3e503_price lin3e17_valb lin3e17_ddj lin3e503_abs lin3e28_merge lin3e503_end.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition finished hb w :=
 exists u, splitB w=Some u /\ isS (okGS (wEof hb u))=true.
Definition last_number P hb T :=
 normal P T /\ Z.to_N T mod 64=32 /\
 solvent (Z.to_N (end_value P hb T)) 1 4 (P+3).
Lemma direct_end hb v a b :
 NF v -> nfz b=true -> (finished hb (v++[a;pinc b;pB]) <->
 a=pB /\ b=pD /\ isS (okGS (wEof hb v))=true).
Proof.
 intros F FB. split.
 - intros (u & U & E). apply splitB_ok in U as [H _].
   apply (f_equal (@rev ps)) in H. rewrite !rev_app_distr in H. cbn [rev app] in H.
   injection H as B A G.
   apply (f_equal (@rev ps)) in G. rewrite !rev_involutive in G.
   subst u. split;[exact A|]. split;[destruct b;try discriminate;reflexivity|exact E].
 - intros (-> & -> & G). exists v. exact (conj (splitB_app _ F) G).
Qed.
Lemma no_alt_end hb v : ~ finished hb (v++[pC;pB;pB]).
Proof.
 intros (u & U & _). apply splitB_ok in U as [H _].
 apply (f_equal (@rev ps)) in H. rewrite !rev_app_distr in H. discriminate.
Qed.
Theorem last_exact P hb T : (2<=P)%nat ->
 ((exists w, landF P T=Some w /\ finished hb w) <-> last_number P hb T).
Proof.
 intro H. unfold last_number. rewrite <-(normal_test P T).
 unfold landF. rewrite !lowW_fast. cbv zeta.
 destruct (tchk P T && isS (okGS (lowW (Z.to_N T) P)))%bool eqn:C.
 2:{ match goal with |- (exists _,(if ?b then _ else _)=_ /\ _) <-> _ => destruct b end;split;try (intros [D _];discriminate).
     - intros (w & A & B). injection A as <-. exact (False_rect _ (no_alt_end _ _ B)).
     - intros (w & A & B). discriminate. }
 apply andb_true_iff in C as [K _].
 pose proof (tchk_Tv _ _ K) as V. apply inside_test in K as (_ & F & _).
 set (y:=Z.to_N T) in *. set (v:=above_base y 2 (P-2)).
 destruct (low_two y) as (a & b & E).
 assert (A:lowW y P=v++[a;b]).
 { unfold v. rewrite <-E,<-base_split. f_equal. lia. }
 pose proof (NF_lowW y P) as N0. pose proof (lowW_length y P) as L.
 rewrite A in N0,L,V |- *. apply NF_app in N0 as [D DN]. assert (FB:nfz b=true) by (exact (Forall_inv (Forall_inv_tail DN))). rewrite length_app in L.
 replace (v++[a;b]) with ((v++[a])++[b]) by (rewrite <-app_assoc;reflexivity).
 rewrite removelast_last,lastP_app,<-app_assoc. cbn [app].
 rewrite <-(last_two _ F),E.
 split.
 - intros (w & B & G). injection B as <-.
   apply (proj1 (direct_end _ _ _ _ D FB)) in G as (-> & -> & R).
   split;[reflexivity|]. split;[reflexivity|]. exact (proj1 (terminal_guard v P hb T D L V) R).
 - intros (_ & X & R). injection X as -> ->. eexists. split;[reflexivity|].
   apply (proj2 (direct_end _ _ _ pD D eq_refl)). split;[reflexivity|]. split;[reflexivity|].
   exact (proj2 (terminal_guard v P hb T D L V) R).
Qed.
