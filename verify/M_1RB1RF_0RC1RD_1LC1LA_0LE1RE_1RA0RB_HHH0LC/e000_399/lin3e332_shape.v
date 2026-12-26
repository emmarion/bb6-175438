From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e37_lean lin3e330_generate lin3e108_l1s lin3e327_plan lin3e332_fast lin3e331_read lin3e332_schedule lin3e332_append lin3e330_five.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Lemma head5 : five_plan=(431,None)::tl five_plan.
Proof. vm_compute. reflexivity. Qed.
Lemma five_lead : lead 5 1953 3 g5 = [send 5 1955 3;send 5 1955 4;L6K 5].
Proof.
 unfold g5. rewrite lead_eq,reset_G by (rewrite head5;discriminate).
 reflexivity.
Qed.
Definition first_gap := start_gap 5 h5 f5.
Local Lemma trlO_none ka i n Gx objs m tl0 : trlO ka i n Gx objs ((m,None)::tl0)=trlO ka (i+2) (m+1) (L6K ka) (OFull (lin3e94_trunc.objT ka i n m Gx)::objs) tl0.
Proof. reflexivity. Qed.
Lemma tail_shape G :
 trlO 5 1739 433 G [] five_plan =
 schedule 5 1741 432 (L6K 5) [] (tl five_plan) ++
 [OFull (Z.to_N ((14-quick 5 1741 434)/3),[send 5 1739 434;G])].
Proof.
 rewrite schedule_ok. rewrite head5 at 1.
 rewrite trlO_none. rewrite <- (postpend 5 (tl five_plan) 1741 432 (L6K 5) []).
 rewrite <- long_ok. reflexivity.
Qed.
