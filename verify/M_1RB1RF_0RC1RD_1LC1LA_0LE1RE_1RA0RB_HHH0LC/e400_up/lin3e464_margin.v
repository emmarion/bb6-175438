From L3 Require lin3e221_loop lin3e255_tick lin3e257_jump lin3e257_measured lin3e258_scale lin3e259_index lin3e283_age lin3e283_scheme lin3e290_peak lin3e300_group lin3e300_plan lin3e313_peel lin3e336_rows lin3e346_reset lin3e374_dates lin3e38_k2 lin3e41_tow lin3e42_fast.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e221_loop lin3e283_age lin3e283_scheme lin3e374_dates lin3e257_measured lin3e259_index lin3e300_plan lin3e313_peel.
Import ListNotations.
From L3 Require Import lin3e255_tick lin3e42_fast lin3e38_k2 lin3e258_scale lin3e346_reset lin3e336_rows lin3e257_jump lin3e300_group lin3e290_peak.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque remB rows_at scheduled lin3e227_relay.balanceAt.
Theorem reserve_turn n irr l R v A z Q top c :
 let ka:=level n in let d:=lowD ka v in let r:=remB ka irr A Q in
 2<=A -> residues d -> clockAt Q=0 ->
 remB ka irr A (Q+3)=affineAt d r 3 ->
 due_here d z (Q+3) (remB ka irr A (Q+3)) ->
 DatedBoth n irr l R [d] A z Q top c ->
 Reserve (dP d) (reset_top d (remB ka irr A (Q+3)) (snd (jumpR d r top 3))).
Proof.
 intros ka d r B Mod C Feed Due [X [T [F _]]].
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (D:LvD d) by exact (root_ok ka (ka+5) (ka+6) v K).
 assert (G:fixedClass d) by exact (hres2_K ka K).
 assert (Fit:fits_at d (source z) Q r 4).
 { intro. rewrite Feed in Due. exact Due. }
 fold ka r in X,T,F. destruct (rows_at [d] z Q r top) as [|s tail]; [contradiction|].
 destruct X as [Date [_ Eq]].
 pose proof (high_four d r s (source z) Q D (regA_PL ka 1 K)
    Mod G (proj1 T) (proj2 F) Date C Fit) as M.
 rewrite Eq in M. unfold new_top in M.
 rewrite Feed,jump_exact by exact (proj1 (proj2 D)).
 rewrite (balance_index d r top 3 (proj1 (proj2 D))) in M. exact M.
Qed.
