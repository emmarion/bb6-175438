From L3 Require lin3e20_zone lin3e257_budget lin3e41_tow lin3f27_link.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e257_budget.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3f27_link.
Local Open Scope nat_scope.
Definition rowD := (ldat*Z*nat*nat*lin3e257_budget.fields)%type.
Fixpoint rowsRuns (ws:list rowD) T :=
 match ws with []=>T | (d,r,u,m,v)::ws'=>rowRuns d r u m v (rowsRuns ws' T) end.
Fixpoint rowsMg (mg:Z) (ws:list rowD) : Z :=
 match ws with []=>mg | (_,_,_,_,v)::ws'=>rowsMg (mg+botMg v)%Z ws' end.
Fixpoint rowsFront fr (ws:list rowD) :=
 match ws with []=>fr | (d,r,u,m,v)::ws'=>rowsFront (rowFront d r u m v fr) ws' end.
Fixpoint rowsGrow (ws:list rowD) :=
 match ws with []=>0 | (d,r,u,m,_)::ws'=>rowGrow d r u m+rowsGrow ws' end.
Fixpoint liftP n P := match n with 0=>P | S a=>liftP a (Pnx P) end.
Lemma botMg_bound v : (1<=botMg v<=2)%Z.
Proof. destruct v as [[[n G] [a|]] [b|]];cbn;lia. Qed.
